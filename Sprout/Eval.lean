module

public import Sprout.Value

/-!
# Evaluation

The reference meaning of a program, as an interpreter written for clarity. `fuel` bounds
how deeply evaluation nests; running out is an error like any other, so every function
here is total.

* Variables are a function's parameters and its `let`s. There are no globals.
* `let` can't redefine a name. A name defined inside an `if` block ends with the block;
  assignments to names from outside it persist.
* Assignment changes a variable or a field of one (`x.f = e`). Since values are never
  shared, that changes nothing else.
* A call statement can pass arguments `inout` (`f(&x.f)`): the callee gets a copy and,
  when it returns, its final value is written back. Two `inout` arguments may not share a
  variable, so no two names ever refer to the same thing. Calls inside expressions pass
  values only.
* Integers are 32-bit; overflow and division by zero are errors.
-/

@[expose] public section

namespace Sprout

abbrev Env := List (String × Value)
abbrev M := Except String

def intMin : Int := -2147483648
def intMax : Int := 2147483647

def checked (n : Int) : M Value :=
  if intMin ≤ n ∧ n ≤ intMax then pure (.int n) else throw s!"overflow: {n}"

def eqv : Value → Value → M Bool
  | .unit, .unit => pure true
  | .int x, .int y => pure (x == y)
  | .bool x, .bool y => pure (x == y)
  | .str x, .str y => pure (x == y)
  | .tag e c, .tag e' c' => pure (e == e' && c == c')
  | a, b => throw s!"can only compare numbers, booleans, strings and enum cases, not {a.show} and {b.show}"

def binop (op : BinOp) (a b : Value) : M Value :=
  match op, a, b with
  | .add, .int x, .int y => checked (x + y)
  | .sub, .int x, .int y => checked (x - y)
  | .mul, .int x, .int y => checked (x * y)
  | .div, .int x, .int y => if y = 0 then throw "division by zero" else checked (x.tdiv y)
  | .mod, .int x, .int y => if y = 0 then throw "division by zero" else checked (x.tmod y)
  | .lt, .int x, .int y => pure (.bool (decide (x < y)))
  | .le, .int x, .int y => pure (.bool (decide (x ≤ y)))
  | .gt, .int x, .int y => pure (.bool (decide (x > y)))
  | .ge, .int x, .int y => pure (.bool (decide (x ≥ y)))
  | .eq, a, b => (eqv a b).map .bool
  | .ne, a, b => (eqv a b).map (.bool ∘ not)
  | .and, .bool x, .bool y => pure (.bool (x && y))
  | .or, .bool x, .bool y => pure (.bool (x || y))
  | .concat, .str x, .str y => pure (.str (x ++ y))
  | .concat, .list x, .list y => pure (.list (x ++ y))
  | op, a, b => throw s!"can't apply {repr op} to {a.show} and {b.show}"

def getField : Value → String → M Value
  | .record n fs, f => match fs.lookup f with
    | some v => pure v
    | none => throw s!"{n} has no field {f}"
  | v, f => throw s!"{v.show} has no field {f}"

def setPath : Value → List String → Value → M Value
  | _, [], v => pure v
  | .record n fs, f :: rest, v => do
    let some old := fs.lookup f | throw s!"{n} has no field {f}"
    let new ← setPath old rest v
    pure (.record n (fs.map fun (k, w) => if k == f then (k, new) else (k, w)))
  | w, f :: _, _ => throw s!"{w.show} has no field {f}"

def getPath (v : Value) : List String → M Value
  | [] => pure v
  | f :: rest => do getPath (← getField v f) rest

/-- `x` and the fields it names, for `x.f.g`. -/
def Expr.path : Expr → Option (String × List String)
  | .var x => some (x, [])
  | .field e f => (e.path).map fun (x, fs) => (x, fs ++ [f])
  | _ => none

def Expr.isRef : Expr → Bool
  | .ref _ => true
  | _ => false

/-- Replace the value of `x`. -/
def envSet (env : Env) (x : String) (v : Value) : Env :=
  env.map fun (k, w) => if k == x then (k, v) else (k, w)

/-- After a block: the outer names, with their values from inside it. -/
def restrict (outer inner : Env) : Env :=
  outer.map fun (k, v) => (k, (inner.lookup k).getD v)

def colorArg : Value → M Color
  | .tag "Color" c => match Color.ofName c with
    | some col => pure col
    | none => throw s!"no color {c}"
  | v => throw s!"expected a Color, got {v.show}"

def intArg : Value → M Int
  | .int n => pure n
  | v => throw s!"expected a number, got {v.show}"

def strArg : Value → M String
  | .str s => pure s
  | v => throw s!"expected a string, got {v.show}"

/-- The built-in functions: `str`, `len` and the drawing items. -/
def builtin (f : String) (args : List Value) : Option (M Value) :=
  match f, args with
  | "str", [.int n] => some (pure (.str (toString n)))
  | "len", [.str s] => some (pure (.int s.length))
  | "rect", [x, y, w, h, c] => some do
      pure (.rect (← intArg x) (← intArg y) (← intArg w) (← intArg h) (← colorArg c))
  | "text", [x, y, s, c] => some do
      pure (.text (← intArg x) (← intArg y) (← strArg s) (← colorArg c))
  | "button", [x, y, w, h, l, fill, ink, act] => some do
      pure (.button (← intArg x) (← intArg y) (← intArg w) (← intArg h) (← strArg l)
        (← colorArg fill) (← colorArg ink) act)
  | "group", [x, y, w, h, .list items] => some do
      unless items.all Value.isDraw do throw "group takes a list of drawing items"
      pure (.group (← intArg x) (← intArg y) (← intArg w) (← intArg h) items)
  | "len", [.list vs] => some (pure (.int vs.length))
  | "at", [.list vs, .int i] => some do
      if h : 0 ≤ i ∧ i.toNat < vs.length then pure vs[i.toNat]
      else throw s!"at: index {i} is outside a list of {vs.length}"
  | "min", [.int a, .int b] => some (pure (.int (min a b)))
  | "max", [.int a, .int b] => some (pure (.int (max a b)))
  | "abs", [.int a] => some (checked (if a < 0 then -a else a))
  | "at", _ | "min", _ | "max", _ | "abs", _ | "ask", _ =>
    some (throw s!"wrong arguments to {f}: {(Value.list args).show}")
  | "str", _ | "len", _ | "rect", _ | "text", _ | "button", _ | "group", _ =>
    some (throw s!"wrong arguments to {f}: {(Value.list args).show}")
  | _, _ => none

mutual

def evalExpr (p : Program) : Nat → Env → Expr → M Value
  | 0, _, _ => throw "out of fuel"
  | n + 1, env, e =>
    match e with
    | .int k => checked k
    | .bool b => pure (.bool b)
    | .str s => pure (.str s)
    | .var x =>
      match env.lookup x with
      | some v => pure v
      | none => if (p.findFn x).isSome then pure (.fn x) else throw s!"unknown name {x}"
    | .field e f => do getField (← evalExpr p n env e) f
    | .tag en c =>
      if en == "Color" then
        if (Color.ofName c).isSome then pure (.tag en c) else throw s!"no color {c}"
      else match p.findEnum en with
        | some d => if d.cases.contains c then pure (.tag en c) else throw s!"{en} has no case {c}"
        | none => throw s!"unknown enum {en}"
    | .record name fields => do
      let some d := p.findStruct name | throw s!"unknown struct {name}"
      let vs ← evalFields p n env fields
      unless vs.length == d.fields.length && d.fields.all (fun (f, _) => (vs.lookup f).isSome) do
        throw s!"{name} needs exactly the fields {", ".intercalate (d.fields.map (·.1))}"
      let ordered ← d.fields.mapM fun (f, t) => do
        let v := (vs.lookup f).getD .unit
        unless v.hasTy t do throw s!"{name}.{f} must be {repr t}, got {v.show}"
        pure (f, v)
      pure (.record name ordered)
    | .list es => do pure (.list (← evalList p n env es))
    | .not e => do
      match ← evalExpr p n env e with
      | .bool b => pure (.bool !b)
      | v => throw s!"! needs a boolean, got {v.show}"
    | .neg e => do
      match ← evalExpr p n env e with
      | .int k => checked (-k)
      | v => throw s!"- needs a number, got {v.show}"
    | .bin op a b => do binop op (← evalExpr p n env a) (← evalExpr p n env b)
    | .call f args => do
      if args.any Expr.isRef then throw s!"inout arguments (&) are only allowed in a call statement"
      let vs ← evalList p n env args
      match builtin f vs with
      | some r => r
      | none => do
        let (r, _) ← callFn p n f vs (args.map fun _ => false)
        pure r
    | .ref _ => throw "& is only allowed on a call's arguments"

def evalList (p : Program) : Nat → Env → List Expr → M (List Value)
  | 0, _, _ => throw "out of fuel"
  | _ + 1, _, [] => pure []
  | n + 1, env, e :: es => do
    let v ← evalExpr p n env e
    pure (v :: (← evalList p n env es))

def evalFields (p : Program) : Nat → Env → List (String × Expr) → M (List (String × Value))
  | 0, _, _ => throw "out of fuel"
  | _ + 1, _, [] => pure []
  | n + 1, env, (f, e) :: rest => do
    let v ← evalExpr p n env e
    pure ((f, v) :: (← evalFields p n env rest))

/-- Arguments of a call statement: `&lvalue` reads the lvalue. -/
def evalArgs (p : Program) : Nat → Env → List Expr → M (List Value)
  | 0, _, _ => throw "out of fuel"
  | _ + 1, _, [] => pure []
  | n + 1, env, a :: as => do
    let v ← match a with
      | .ref lv => do
        let some (x, fs) := lv.path | throw "& needs a variable or a field of one"
        let some root := env.lookup x | throw s!"unknown variable {x}"
        getPath root fs
      | e => evalExpr p n env e
    pure (v :: (← evalArgs p n env as))

/-- Call `f`: its result, and the final values of its parameters. `refs` says which
arguments were passed `inout`; they must be exactly the `inout` parameters. -/
def callFn (p : Program) : Nat → String → List Value → List Bool → M (Value × List Value)
  | 0, _, _, _ => throw "out of fuel"
  | n + 1, f, args, refs => do
    let some fn := p.findFn f | throw s!"unknown function {f}"
    unless fn.params.length == args.length do
      throw s!"{f} takes {fn.params.length} arguments, got {args.length}"
    for (prm, a, r) in fn.params.zip (args.zip refs) do
      unless prm.inout == r do
        throw (if prm.inout then s!"{f}: pass {prm.name} with & (it is inout), in a call statement"
          else s!"{f}: {prm.name} is not inout; pass it without &")
      unless a.hasTy prm.ty do throw s!"{f}: {prm.name} must be {repr prm.ty}, got {a.show}"
    let env := (fn.params.zip args).map fun (prm, a) => (prm.name, a)
    let (env', r) ← execStmts p n env fn.body
    let r := r.getD .unit
    unless r.hasTy fn.ret do throw s!"{f} must return {repr fn.ret}, returned {r.show}"
    pure (r, fn.params.map fun prm => (env'.lookup prm.name).getD .unit)

def execStmts (p : Program) : Nat → Env → List Stmt → M (Env × Option Value)
  | 0, _, _ => throw "out of fuel"
  | _ + 1, env, [] => pure (env, none)
  | n + 1, env, s :: ss => do
    let (env', r) ← execStmt p n env s
    match r with
    | some v => pure (env', some v)
    | none => execStmts p n env' ss

def execStmt (p : Program) : Nat → Env → Stmt → M (Env × Option Value)
  | 0, _, _ => throw "out of fuel"
  | n + 1, env, s =>
    match s with
    | .let_ x e => do
      if (env.lookup x).isSome then throw s!"{x} is already defined"
      let v ← evalExpr p n env e
      pure (env ++ [(x, v)], none)
    | .assign x path e => do
      let some old := env.lookup x | throw s!"unknown variable {x}"
      let v ← evalExpr p n env e
      pure (envSet env x (← setPath old path v), none)
    | .if_ c t f => do
      match ← evalExpr p n env c with
      | .bool b =>
        let (inner, r) ← execStmts p n env (if b then t else f)
        pure (restrict env inner, r)
      | v => throw s!"if needs a boolean, got {v.show}"
    | .ret none => pure (env, some .unit)
    | .ret (some e) => do pure (env, some (← evalExpr p n env e))
    | .expr (.call "ask" [.ref lv, req]) => do
      let some (x, fs) := lv.path | throw "ask needs &ctx.<server>"
      let some root := env.lookup x | throw s!"unknown variable {x}"
      match ← getPath root fs with
      | .cap t sent =>
        let r ← evalExpr p n env req
        pure (envSet env x (← setPath root fs (.cap t (sent ++ [r]))), none)
      | v => throw s!"ask needs a capability, got {v.show}"
    | .expr (.call "ask" _) => throw "use ask(&ctx.<server>, request)"
    | .for_ x e body => do
      if (env.lookup x).isSome then throw s!"{x} is already defined"
      match ← evalExpr p n env e with
      | .list vs =>
        let mut env := env
        for v in vs do
          let (inner, r) ← execStmts p n (env ++ [(x, v)]) body
          env := restrict env inner
          if let some v := r then return (env, some v)
        pure (env, none)
      | v => throw s!"for needs a list, got {v.show}"
    | .expr (.call f args) => do
      let paths := args.map fun a => match a with
        | .ref lv => lv.path
        | _ => none
      let roots := paths.filterMap (·.map (·.1))
      unless roots.eraseDups.length == roots.length do
        throw s!"{f}: the same variable is passed inout twice"
      let vs ← evalArgs p n env args
      if (builtin f vs).isSome then throw s!"{f} has no effect as a statement"
      let (_, finals) ← callFn p n f vs (args.map Expr.isRef)
      let mut env := env
      for (path, v) in paths.zip finals do
        if let some (x, fs) := path then
          let some old := env.lookup x | throw s!"unknown variable {x}"
          env := envSet env x (← setPath old fs v)
      pure (env, none)
    | .expr _ => throw "a statement must be let, an assignment, if, return or a call"

end

end Sprout
