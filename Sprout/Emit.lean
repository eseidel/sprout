import Sprout.Syntax
import Sprout.Eval

/-!
# Translating a program into a clean Lean model

Each enum becomes an inductive type, each struct a structure, and each function a Lean
function returning `Except String`, written in `do` notation so it reads like the source.
It fails exactly where the interpreter would: overflow, division by zero, `at` out of
range, running out of fuel in a recursive function.

* A function with `inout` parameters returns its result paired with their final values,
  `(r, p₁, …, pₖ)`; a call statement writes them back.
* The capabilities in `ctx` become `Ctx`, a structure with one list per server of the
  requests sent through it: `ask(&ctx.bank, r)` appends `r`.
* Each type gets `toValue`, the interpreter's value for it, so the model's screens and
  requests are the same values promises read (`Sprout.Trace`).
* `Model` ties the app's `init`, `view`, `update` and `on_<server>` and the server's
  contract (`<server>_allows`) to the platform's semantics (`Sprout.Model`).

The translation is checked against the interpreter by `serve --diff` on random taps and
replies. See `Sprout.Clean`.
-/

namespace Sprout.Emit

structure Ctx where
  prog : Program
  /-- The type of button actions: `update`'s message type. -/
  action : String
  /-- The function being emitted, if it calls itself. -/
  self : Option String := none
  /-- The function being emitted's `inout` parameters, returned with its result. -/
  outs : List String := []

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
  | .expr (.call _ args) => args.filterMap fun a => match a with
    | .ref lv => (Expr.path lv).map (·.1)
    | _ => none
  | _ => []

def builtins : List String :=
  ["str", "len", "rect", "text", "button", "group", "at", "min", "max", "abs", "ask"]

partial def expr (c : Ctx) : Expr → Except String String
  | .int k =>
    if intMin ≤ k ∧ k ≤ intMax then pure (if k < 0 then s!"({k} : Int)" else s!"({k} : Int)")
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
    | "at", [xs, i] => pure s!"(← atE {xs} {i})"
    | "min", [a, b] => pure s!"(min {a} {b})"
    | "max", [a, b] => pure s!"(max {a} {b})"
    | "abs", [a] => pure s!"(← chk (if {a} < 0 then -{a} else {a}))"
    | _, _ =>
      match c.prog.findFn f with
      | none => throw s!"unknown function {f}"
      | some fn =>
        if fn.params.any (·.inout) then throw s!"{f} has inout parameters: call it as a statement"
        else if c.self == some f then pure s!"(← {q f}.go fuel{sp})" else pure s!"(← {q f}{sp})"
  | .ref _ => throw "& is only allowed on a call statement's arguments"

/-- `x.f.g := e` as a nested structure update. -/
def assignPath (x : String) (path : List String) (v : String) : String :=
  let rec go (base : String) : List String → String
    | [] => v
    | f :: rest => s!"\{ {base} with {q f} := {go s!"{base}.{q f}" rest} }"
  go (q x) path

def readPath (x : String) (path : List String) : String :=
  path.foldl (fun acc f => s!"({acc}).{q f}") (q x)

/-- `return v`, with the `inout` parameters' final values. -/
def retWith (c : Ctx) (v : String) : String :=
  if c.outs.isEmpty then s!"return {v}"
  else s!"return ({v}, " ++ ", ".intercalate (c.outs.map q) ++ ")"

partial def stmts (c : Ctx) (ind : String) (n : Nat) : List Stmt → Except String (List String)
  | [] => pure []
  | s :: ss => do
    let here ← match s with
      | .let_ x e => do pure [s!"{ind}let mut {q x} := {← expr c e}"]
      | .assign x path e => do pure [s!"{ind}{q x} := {assignPath x path (← expr c e)}"]
      | .if_ cond t f => do
        let t' ← stmts c (ind ++ "  ") n t
        let t' := if t'.isEmpty then [ind ++ "  pure ()"] else t'
        let f' ← stmts c (ind ++ "  ") n f
        pure ([s!"{ind}if {← expr c cond} then"] ++ t' ++
          (if f'.isEmpty then [] else [s!"{ind}else"] ++ f'))
      | .ret none => pure [ind ++ retWith c "()"]
      | .ret (some e) => do pure [ind ++ retWith c (← expr c e)]
      | .for_ x e body => do
        let b ← stmts c (ind ++ "  ") n body
        let b := if b.isEmpty then [ind ++ "  pure ()"] else b
        pure ([s!"{ind}for {q x} in {← expr c e} do"] ++ b)
      | .expr (.call "ask" [.ref lv, req]) => do
        let some (x, fs) := lv.path | throw "ask needs &ctx.<server>"
        pure [s!"{ind}{q x} := {assignPath x fs s!"{readPath x fs} ++ [{← expr c req}]"}"]
      | .expr (.call f args) => do
        let some fn := c.prog.findFn f | throw s!"unknown function {f}"
        let refs := args.filterMap fun a => match a with
          | .ref lv => lv.path
          | _ => none
        let as ← args.mapM fun a => match a with
          | .ref lv => match lv.path with
            | some (x, fs) => pure (readPath x fs)
            | none => throw "& needs a variable or a field of one"
          | e => expr c e
        let sp := String.join (as.map (" " ++ ·))
        let call := if c.self == some f then s!"{q f}.go fuel{sp}" else s!"{q f}{sp}"
        if refs.isEmpty || !fn.params.any (·.inout) then
          throw s!"calling {f} as a statement has no effect"
        let names := (List.range refs.length).map fun i => s!"out{n}_{i}"
        let pat := "(_, " ++ ", ".intercalate names ++ ")"
        let writes := (refs.zip names).map fun ((x, fs), v) => s!"{ind}{q x} := {assignPath x fs v}"
        pure ([s!"{ind}let {pat} ← {call}"] ++ writes)
      | .expr _ => throw "a statement must be let, an assignment, if, for, return or a call"
    pure (here ++ (← stmts c ind (n + 1) ss))

def retTy (c : Ctx) (f : Fn) : String :=
  let outs := f.params.filter (·.inout)
  if outs.isEmpty then tyStr c f.ret
  else "(" ++ " × ".intercalate ((f.ret :: outs.map (·.ty)).map (tyStr c)) ++ ")"

def fnDef (c : Ctx) (f : Fn) : Except String String := do
  let recursive := (f.body.flatMap stmtCalls).contains f.name
  let outs := (f.params.filter (·.inout)).map (·.name)
  let c := { c with self := if recursive then some f.name else none, outs }
  let params := String.join (f.params.map fun p => s!" ({q p.name} : {tyStr c p.ty})")
  let ret := s!"Except String ({retTy c f})"
  let ind := if recursive then "    " else "  "
  let body ← stmts c ind 0 f.body
  let assigned := f.body.flatMap stmtAssigns ++ outs
  let mutParams := (f.params.filter (assigned.contains ·.name)).map fun p =>
    s!"{ind}let mut {q p.name} := {q p.name}"
  let endsInReturn := match f.body.getLast? with
    | some (.ret _) => true
    | _ => false
  let tail := if endsInReturn then []
    else if f.ret == .unit then [ind ++ retWith c "()"]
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
partial def order (p : Program) (fns : List Fn) : List Fn := Id.run do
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
  for f in fns do
    (done, out) := visit f done out
  return out.toList

partial def tyNames : Ty → List String
  | .named n => [n]
  | .list t => tyNames t
  | _ => []

/-- Structs in an order where each comes after the ones its fields use. -/
partial def structOrder (p : Program) : List StructDecl := Id.run do
  let mut done : List String := []
  let mut out : Array StructDecl := #[]
  let rec visit (s : StructDecl) (done : List String) (out : Array StructDecl) :
      List String × Array StructDecl :=
    if done.contains s.name then (done, out) else
      let done := s.name :: done
      let (done, out) := (s.fields.flatMap (tyNames ·.2)).foldl (init := (done, out)) fun (d, o) n =>
        match p.findStruct n with
        | some t => visit t d o
        | none => (d, o)
      (done, out.push s)
  for s in p.structs do
    (done, out) := visit s done out
  return out.toList

/-- The interpreter's value of `x : t`. -/
partial def valueOf (c : Ctx) (t : Ty) (x : String) : String :=
  match t with
  | .int => s!"(Value.int {x})"
  | .bool => s!"(Value.bool {x})"
  | .string => s!"(Value.str {x})"
  | .unit | .fn => "Value.unit"
  | .list t => s!"(Value.list ({x}.map fun v => {valueOf c t "v"}))"
  | .draw => s!"(Item.toValue {c.action}.toValue {x})"
  | .named n => s!"({n}.toValue {x})"

def capType (s : String) : String := String.ofList (s.toList.modifyHead Char.toUpper)

/-- The most statements a function may have. A longer one is hard to prove anything about. -/
def maxStmts : Nat := 24

partial def countStmts : List Stmt → Nat
  | [] => 0
  | .if_ _ t f :: rest => 1 + countStmts t + countStmts f + countStmts rest
  | .for_ _ _ b :: rest => 1 + countStmts b + countStmts rest
  | _ :: rest => 1 + countStmts rest

def actionOf (p : Program) : String :=
  match p.findFn "update" with
  | some f => match f.params with
    | _ :: m :: _ => tyStr { prog := p, action := "Unit" } m.ty
    | _ => "Unit"
  | none => "Unit"

/-- A module's imports, directly or through another. -/
partial def importsOf (p : Program) (m : String) : List String :=
  let direct := (p.modules.filter (·.1 == m)).flatMap (·.2) ++ (if p.uses.contains m then [] else p.uses)
  (direct ++ direct.flatMap (importsOf p)).eraseDups

/-- What module `m` may not do: call another module's private functions, or call into a
module it doesn't import, or have a function that is too long. (Lean itself refuses the
rest: naming another module's hidden fields.) -/
def checkModule (p : Program) (m : String) : Except String Unit := do
  for f in p.fns.filter (·.mod == m) do
    unless p.uses.contains m || countStmts f.body ≤ maxStmts do
      throw s!"{f.name} has {countStmts f.body} statements, and a function may have {maxStmts}: split it up"
    for g in (f.body.flatMap stmtCalls).eraseDups do
      if let some gf := p.findFn g then
        unless gf.mod == m do
          unless m == "" || (importsOf p m).contains gf.mod do
            throw s!"{f.name} calls {g}, but module {m} doesn't import {gf.mod}"
          unless gf.isPub || gf.mod == "" do
            throw s!"{f.name} calls {g}, which is private to module {gf.mod}"
          if gf.mod == "" then throw s!"{f.name} calls {g}, but modules can't call the app"

/-- One module of the app as a Lean module, `<root>.<Module>`. Its functions' bodies and its
hidden structs' fields stay inside it: whoever imports it sees signatures, and can prove
things only from what is proved about them. The servers' contracts, and the app around the
modules (`""`), are open. -/
def moduleFile (p : Program) (ns root m : String) : Except String String := do
  checkModule p m
  let isOpen := m == "" || p.uses.contains m
  let c : Ctx := { prog := p, action := actionOf p }
  let enums := (p.enums.filter (·.mod == m)).map fun e =>
    s!"inductive {e.name} where\n" ++ String.join (e.cases.map (s!"  | {·}\n")) ++
      "  deriving DecidableEq, Repr, Inhabited\n\n" ++
      s!"def {e.name}.toValue : {e.name} → Value\n" ++
      String.join (e.cases.map fun k => s!"  | .{k} => .tag \"{e.name}\" \"{k}\"\n")
  let structs := ((structOrder p).filter (·.mod == m)).map fun s =>
    let hide := !(s.isPub || isOpen)
    let toValue := s!"def {s.name}.toValue (x : {s.name}) : Value :=\n  .record \"{s.name}\" [" ++
      ", ".intercalate (s.fields.map fun (f, t) => s!"(\"{f}\", {valueOf c t s!"x.{q f}"})") ++ "]\n"
    (s.isPub || isOpen, s!"structure {s.name} where\n" ++ (if hide then "  private mk ::\n" else "") ++
      String.join (s.fields.map fun (f, t) => s!"  {if hide then "private " else ""}{q f} : {tyStr c t}\n") ++
      "  deriving DecidableEq, Repr, Inhabited\n\n" ++ toValue)
  let ctx := if m != "" || p.uses.isEmpty then [] else [
    "structure Ctx where\n" ++ String.join (p.uses.map fun s => s!"  {q s} : List {capType s}Request\n") ++
      "  deriving DecidableEq, Repr, Inhabited\n"]
  let fns ← ((order p p.fns).filter (·.mod == m)).mapM fun f => do
    let d ← fnDef c f
    pure (if f.isPub || isOpen then d else "private " ++ d)
  let model := match m, p.uses with
    | "", [s] =>
      let req := s!"{capType s}Request"
      let rep := s!"{capType s}Reply"
      [s!"/-- The app, for the platform's semantics (`Sprout.Model`). -/
def model : Model State {c.action} {req} {rep} where
  server := \"{s}\"
  init := do
    let (st, ctx) ← «init» ⟨[]⟩
    pure (st, ctx.{q s})
  view := «view»
  update st m := do
    let (st, ctx) ← «update» st m ⟨[]⟩
    pure (st, ctx.{q s})
  reply st r a := do
    let (st, ctx) ← «on_{s}» st r a ⟨[]⟩
    pure (st, ctx.{q s})
  allows := «{s}_allows»
  msg := {c.action}.toValue
  req := {req}.toValue
  rep := {rep}.toValue
"]
    | _, _ => []
  let imports := if m == "" then (p.modules.map (·.1)).filter (· != "") |>.eraseDups else importsOf p m
  let section_ (o : Bool) (parts : List String) : String :=
    if parts.isEmpty then "" else
      s!"{if o then "@[expose] " else ""}public section\n\n" ++ "\n".intercalate parts ++ "\nend\n\n"
  pure <| "module\n-- Generated from .sprout source by Sprout.Emit. Do not edit.\npublic import Sprout.Model\n" ++
    String.join (imports.map fun i => s!"public import {root}.{capType i}\n") ++
    s!"\nnamespace {ns}\nopen Sprout Sprout.Clean\n\nset_option linter.unusedVariables false\n\n" ++
    section_ true (enums ++ (structs.filter (·.1)).map (·.2) ++ ctx) ++
    section_ false ((structs.filter (!·.1)).map (·.2)) ++
    section_ isOpen (fns ++ model) ++
    s!"end {ns}\n"

end Sprout.Emit
