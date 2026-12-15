import Sprout.Syntax
import Sprout.Eval

/-!
# Translating a program into a clean Lean model

Each struct becomes a structure, each enum an inductive type, and each function a Lean
function returning `Except String`, written in `do` notation so it reads like the
source. A function that calls itself takes a fuel argument (like the interpreter), so
the model is total. See `Sprout.Clean`.

Supported for now: the messages style (`update(st, m)`). `inout` and function values are
not translated yet.
-/

namespace Sprout.Emit

structure Ctx where
  prog : Program
  /-- The type of button actions: `update`'s message type. -/
  action : String
  /-- The function being emitted, if it calls itself. -/
  self : Option String := none

def q (x : String) : String := s!"«{x}»"

partial def tyStr (c : Ctx) : Ty → String
  | .int => "Int" | .bool => "Bool" | .string => "String" | .unit => "Unit"
  | .list t => s!"List ({tyStr c t})"
  | .draw => s!"Item {c.action}"
  | .fn => "Unit"
  | .named n => n

def colorStr (k : String) : String :=
  "Color." ++ String.ofList (k.toList.modifyHead Char.toLower)

partial def exprCalls : Expr → List String
  | .call f args => f :: args.flatMap exprCalls
  | .field e _ | .not e | .neg e | .ref e => exprCalls e
  | .bin _ a b => exprCalls a ++ exprCalls b
  | .record _ fs => fs.flatMap (exprCalls ·.2)
  | .list es => es.flatMap exprCalls
  | _ => []

partial def stmtCalls : Stmt → List String
  | .let_ _ e | .assign _ _ e | .expr e | .ret (some e) => exprCalls e
  | .if_ c t f => exprCalls c ++ t.flatMap stmtCalls ++ f.flatMap stmtCalls
  | .for_ _ e b => exprCalls e ++ b.flatMap stmtCalls
  | .ret none => []

partial def stmtAssigns : Stmt → List String
  | .assign x _ _ => [x]
  | .if_ _ t f => t.flatMap stmtAssigns ++ f.flatMap stmtAssigns
  | .for_ _ _ b => b.flatMap stmtAssigns
  | _ => []

def builtins : List String := ["str", "len", "rect", "text", "button", "group"]

partial def expr (c : Ctx) : Expr → Except String String
  | .int k =>
    if intMin ≤ k ∧ k ≤ intMax then pure (if k < 0 then s!"({k})" else toString k)
    else throw s!"literal {k} overflows"
  | .bool b => pure (toString b)
  | .str s => pure s.quote
  | .var x => pure (q x)
  | .field e f => do pure s!"({← expr c e}).{q f}"
  | .tag "Color" k => pure (colorStr k)
  | .tag e k => pure s!"{e}.{k}"
  | .record n fs => do
    let parts ← fs.mapM fun (f, e) => do pure s!"{q f} := {← expr c e}"
    pure ("({ " ++ ", ".intercalate parts ++ " } : " ++ n ++ ")")
  | .list es => do pure ("[" ++ ", ".intercalate (← es.mapM (expr c)) ++ "]")
  | .not e => do pure s!"(!{← expr c e})"
  | .neg e => do pure s!"(← chk (-{← expr c e}))"
  | .bin op a b => do
    let a ← expr c a
    let b ← expr c b
    pure <| match op with
      | .add => s!"(← chk ({a} + {b}))"
      | .sub => s!"(← chk ({a} - {b}))"
      | .mul => s!"(← chk ({a} * {b}))"
      | .div => s!"(← sdiv {a} {b})"
      | .mod => s!"(← smod {a} {b})"
      | .eq => s!"(decide ({a} = {b}))"
      | .ne => s!"(decide ({a} ≠ {b}))"
      | .lt => s!"(decide ({a} < {b}))"
      | .le => s!"(decide ({a} ≤ {b}))"
      | .gt => s!"(decide ({a} > {b}))"
      | .ge => s!"(decide ({a} ≥ {b}))"
      | .and => s!"({a} && {b})"
      | .or => s!"({a} || {b})"
      | .concat => s!"({a} ++ {b})"
  | .call f args => do
    let as ← args.mapM (expr c)
    let sp := String.join (as.map (" " ++ ·))
    match f, as with
    | "str", [a] => pure s!"(toString {a})"
    | "len", [a] => pure s!"(({a}).length : Int)"
    | "rect", _ => pure s!"(Item.rect{sp})"
    | "text", _ => pure s!"(Item.text{sp})"
    | "button", _ => pure s!"(Item.button{sp})"
    | "group", _ => pure s!"(Item.group{sp})"
    | _, _ =>
      if c.self == some f then pure s!"(← {q f}.go fuel{sp})" else pure s!"(← {q f}{sp})"
  | .ref _ => throw "inout (&) is not translated yet"

/-- `x.f.g := e` as a nested structure update. -/
def assignPath (x : String) (path : List String) (v : String) : String :=
  let rec go (base : String) : List String → String
    | [] => v
    | f :: rest => s!"\{ {base} with {q f} := {go s!"{base}.{q f}" rest} }"
  go (q x) path

partial def stmts (c : Ctx) (ind : String) : List Stmt → Except String (List String)
  | [] => pure []
  | s :: ss => do
    let here ← match s with
      | .let_ x e => do pure [s!"{ind}let mut {q x} := {← expr c e}"]
      | .assign x path e => do pure [s!"{ind}{q x} := {assignPath x path (← expr c e)}"]
      | .if_ cond t f => do
        let t' ← stmts c (ind ++ "  ") t
        let t' := if t'.isEmpty then [ind ++ "  pure ()"] else t'
        let f' ← stmts c (ind ++ "  ") f
        pure ([s!"{ind}if {← expr c cond} then"] ++ t' ++
          (if f'.isEmpty then [] else [s!"{ind}else"] ++ f'))
      | .ret none => pure [s!"{ind}return ()"]
      | .ret (some e) => do pure [s!"{ind}return {← expr c e}"]
      | .expr _ => throw "call statements (inout) are not translated yet"
      | .for_ .. => throw "for loops are not translated yet"
    pure (here ++ (← stmts c ind ss))

def fnDef (c : Ctx) (f : Fn) : Except String String := do
  if f.params.any (·.inout) then throw s!"{f.name}: inout parameters are not translated yet"
  let recursive := (f.body.flatMap stmtCalls).contains f.name
  let c := { c with self := if recursive then some f.name else none }
  let params := String.join (f.params.map fun p => s!" ({q p.name} : {tyStr c p.ty})")
  let ret := s!"Except String ({tyStr c f.ret})"
  let ind := if recursive then "    " else "  "
  let body ← stmts c ind f.body
  let assigned := f.body.flatMap stmtAssigns
  let mutParams := (f.params.filter (assigned.contains ·.name)).map fun p =>
    s!"{ind}let mut {q p.name} := {q p.name}"
  let endsInReturn := match f.body.getLast? with
    | some (.ret _) => true
    | _ => false
  let tail := if endsInReturn then []
    else if f.ret == .unit then [s!"{ind}return ()"]
    else [s!"{ind}throw \"{f.name} must return a value\""]
  let lines := mutParams ++ body ++ tail
  if recursive then
    let args := String.join (f.params.map fun p => s!" {q p.name}")
    pure <| s!"def {q f.name}.go (fuel : Nat){params} : {ret} :=\n  match fuel with\n" ++
      s!"  | 0 => throw \"{f.name}: out of fuel\"\n  | fuel + 1 => do\n" ++ "\n".intercalate lines ++
      s!"\n\ndef {q f.name}{params} : {ret} := {q f.name}.go 1000{args}\n"
  else
    pure (s!"def {q f.name}{params} : {ret} := do\n" ++ "\n".intercalate lines ++ "\n")

/-- Functions in an order where each comes after the ones it calls. -/
partial def order (p : Program) : List Fn := Id.run do
  let mut done : List String := []
  let mut out : Array Fn := #[]
  let rec visit (f : Fn) (done : List String) (out : Array Fn) : List String × Array Fn :=
    if done.contains f.name then (done, out) else
      let done := f.name :: done
      let (done, out) := (f.body.flatMap stmtCalls).foldl (init := (done, out)) fun (d, o) g =>
        match p.findFn g with
        | some gf => visit gf d o
        | none => (d, o)
      (done, out.push f)
  for f in p.fns do
    (done, out) := visit f done out
  return out.toList

def program (p : Program) (ns : String) : Except String String := do
  let action := match p.findFn "update" with
    | some f => match f.params with
      | [_, m] => tyStr { prog := p, action := "Unit" } m.ty
      | _ => "Unit"
    | none => "Unit"
  let c : Ctx := { prog := p, action }
  let enums := p.enums.map fun e =>
    s!"inductive {e.name} where\n" ++ String.join (e.cases.map (s!"  | {·}\n")) ++
      "  deriving DecidableEq, Repr\n"
  let structs := p.structs.map fun s =>
    s!"structure {s.name} where\n" ++
      String.join (s.fields.map fun (f, t) => s!"  {q f} : {tyStr c t}\n") ++
      "  deriving DecidableEq, Repr\n"
  let fns ← (order p).mapM (fnDef c)
  pure <| s!"-- Generated from .sprout source by Sprout.Emit. Do not edit.\nimport Sprout.Clean\n\n" ++
    s!"namespace {ns}\nopen Sprout Sprout.Clean\n\n" ++ "\n".intercalate (enums ++ structs ++ fns) ++
    s!"\nend {ns}\n"

end Sprout.Emit
