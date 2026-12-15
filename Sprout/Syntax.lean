module

/-!
# Syntax

A program is structs, enums and functions. Statements and expressions are what the
parser (`Sprout.Parse`) produces from `.sprout` source.
-/

@[expose] public section

namespace Sprout

inductive BinOp where
  | add | sub | mul | div | mod
  | eq | ne | lt | le | gt | ge
  | and | or
  | concat
  deriving Repr, DecidableEq

inductive Expr where
  | int : Int → Expr
  | bool : Bool → Expr
  | str : String → Expr
  | var : String → Expr
  /-- `e.f` -/
  | field : Expr → String → Expr
  /-- `Enum.Case` -/
  | tag : String → String → Expr
  /-- `Name { f: e, ... }` -/
  | record : String → List (String × Expr) → Expr
  /-- `[e, ...]` -/
  | list : List Expr → Expr
  | not : Expr → Expr
  | neg : Expr → Expr
  | bin : BinOp → Expr → Expr → Expr
  /-- `f(a, &b)`: arguments marked `&` (`ref`) are passed `inout`. -/
  | call : String → List Expr → Expr
  /-- `&x.f`: only as an argument of a call statement. -/
  | ref : Expr → Expr
  deriving Repr, Inhabited

inductive Stmt where
  /-- `let x = e;` -/
  | let_ : String → Expr → Stmt
  /-- `x.f.g = e;` -/
  | assign : String → List String → Expr → Stmt
  /-- `if c { .. } else { .. }` -/
  | if_ : Expr → List Stmt → List Stmt → Stmt
  /-- `return e;` (`return;` returns unit) -/
  | ret : Option Expr → Stmt
  /-- A call, for its effect on `inout` arguments. -/
  | expr : Expr → Stmt
  /-- `for x in list { .. }` -/
  | for_ : String → Expr → List Stmt → Stmt
  deriving Repr, Inhabited

inductive Ty where
  | int | bool | string | draw | fn | unit
  /-- `List<T>`: a list of `T`s. -/
  | list : Ty → Ty
  | named : String → Ty
  deriving Repr, DecidableEq, Inhabited

structure Param where
  name : String
  inout : Bool
  ty : Ty
  deriving Repr

structure Fn where
  name : String
  params : List Param
  ret : Ty
  body : List Stmt
  /-- Its module: the file that starts `module <name>;`, or `""` for the rest of the app. -/
  mod : String := ""
  /-- May other modules call it? -/
  isPub : Bool := false
  deriving Repr, Inhabited

structure StructDecl where
  name : String
  fields : List (String × Ty)
  mod : String := ""
  /-- May other modules use its fields? If not, they can only hold one and pass it on. -/
  isPub : Bool := false
  deriving Repr

structure EnumDecl where
  name : String
  cases : List String
  mod : String := ""
  deriving Repr

structure Program where
  structs : List StructDecl := []
  enums : List EnumDecl := []
  fns : List Fn := []
  /-- The screen's width and height in pixels, if the app declares one. -/
  screen : Option (Nat × Nat) := none
  /-- Servers the app talks to (`uses bank;`). The platform hands it one capability for
  each, in `ctx`. -/
  uses : List String := []
  /-- Each module, with the modules it imports. -/
  modules : List (String × List String) := []
  deriving Repr, Inhabited

def Program.append (a b : Program) : Program :=
  ⟨a.structs ++ b.structs, a.enums ++ b.enums, a.fns ++ b.fns,
    a.screen <|> b.screen, a.uses ++ b.uses, a.modules ++ b.modules⟩

def Program.findFn (p : Program) (f : String) : Option Fn := p.fns.find? (·.name == f)
def Program.findStruct (p : Program) (n : String) : Option StructDecl :=
  p.structs.find? (·.name == n)
def Program.findEnum (p : Program) (n : String) : Option EnumDecl := p.enums.find? (·.name == n)

end Sprout
