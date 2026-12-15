module

public import Sprout.Eval
public import Sprout.Draw

/-!
# Apps

An app is a program with:

* `fn init() -> State`: the state it launches into;
* `fn view(st: State) -> List`: what to draw, as a display list;
* and what a button does, in one of two styles:
  - **handlers:** the button's action is a function `fn on_x(inout st: State)`, which may
    change the state it is handed and nothing else;
  - **messages:** the button's action is a value (an enum case), and
    `fn update(st: State, m: Msg) -> State` returns the new state.

The platform keeps the state between taps and routes each tap to the topmost button
under it (`hit`). A tap on no button changes nothing.
-/

@[expose] public section

namespace Sprout

def fuel : Nat := 1000000

def launch (p : Program) : M Value := do
  let (st, _) ← callFn p fuel "init" [] []
  pure st

def view (p : Program) (st : Value) : M (List Value) := do
  match ← callFn p fuel "view" [st] [false] with
  | (.list items, _) =>
    unless items.all Value.isDraw do throw "view must return a list of drawing items"
    pure items
  | (v, _) => throw s!"view must return a list, returned {v.show}"

def tap (p : Program) (st : Value) (pos : Pos) : M Value := do
  let items ← view p st
  match listHit items pos with
  | none => pure st
  | some (.fn h) =>
    let (_, finals) ← callFn p fuel h [st] [true]
    pure (finals.headD st)
  | some msg =>
    let (st', _) ← callFn p fuel "update" [st, msg] [false, false]
    pure st'

/-! ## Servers and capabilities

An app that `uses bank;` gets `ctx: Ctx`, a record holding one capability per server
(`ctx.bank`), and talks to the server only through it: `ask(&ctx.bank, request)`. `init`
and `update` take `inout ctx: Ctx`. Each server reply arrives later through
`fn on_bank(st: State, req: Request, reply: Reply, inout ctx: Ctx) -> State`.

A server lives in `servers/<name>/`. Its contract has `fn <name>_replies(req) -> List`
(example replies, including bad ones, that the checker tries) and
`fn <name>_allows(req, reply) -> Bool` (the rule every reply follows). A stand-in server
for trying apps is either stateless, `fn <name>_serve(req) -> Reply`, or has its own state:

* `fn <name>_start() -> S`;
* `fn <name>_handle(srv: S, req) -> Step`, where `Step` has fields `server`, `answered`
  and `reply`: a request it doesn't answer yet waits, and is offered again later;
* `fn <name>_tick(srv: S) -> S`: time passes (other activity at the bank).

Stand-in servers aren't proved. Every reply they send is checked against `_allows`.
-/

/-- Everything the platform keeps for a running app. -/
structure World where
  st : Value
  ctx : Value
  /-- Requests sent and not yet answered: the server and the request. -/
  pending : List (String × Value) := []
  /-- The stand-in servers' own state, by server. -/
  servers : List (String × Value) := []
  deriving Inhabited

def World.show (w : World) : String :=
  w.st.show ++ (if w.pending.isEmpty then "" else
    " waiting on " ++ ", ".intercalate (w.pending.map fun (s, r) => s!"{s} {r.show}"))

def capType (s : String) : String := String.ofList (s.toList.modifyHead Char.toUpper)

def newCtx (p : Program) : Value :=
  .record "Ctx" (p.uses.map fun s => (s, .cap (capType s) []))

/-- Take the requests out of `ctx`'s capabilities and queue them. -/
def collect (p : Program) (w : World) (ctx : Value) : World :=
  match ctx with
  | .record n fs =>
    let sent := fs.flatMap fun (k, v) => match v with
      | .cap _ rs => rs.map (k, ·)
      | _ => []
    let ctx := .record n (fs.map fun (k, v) => match v with
      | .cap t _ => (k, .cap t [])
      | v => (k, v))
    { w with ctx, pending := w.pending ++ sent }
  | _ => { w with ctx := newCtx p }

def usesCtx (p : Program) (f : String) (n : Nat) : Bool :=
  match p.findFn f with
  | some fn => fn.params.length == n
  | none => false

def launchW (p : Program) : M World := do
  if usesCtx p "init" 1 then
    let (st, finals) ← callFn p fuel "init" [newCtx p] [true]
    pure (collect p { st, ctx := .unit } (finals.headD (newCtx p)))
  else
    pure { st := ← launch p, ctx := newCtx p }

def tapW (p : Program) (w : World) (pos : Pos) : M World := do
  let items ← view p w.st
  match listHit items pos with
  | none => pure w
  | some (.fn h) =>
    let (_, finals) ← callFn p fuel h [w.st] [true]
    pure { w with st := finals.headD w.st }
  | some msg =>
    if usesCtx p "update" 3 then
      let (st, finals) ← callFn p fuel "update" [w.st, msg, w.ctx] [false, false, true]
      pure (collect p { w with st } (finals.getD 2 w.ctx))
    else
      let (st, _) ← callFn p fuel "update" [w.st, msg] [false, false]
      pure { w with st }

/-- The replies the contract allows to pending request `k`. -/
def allowedReplies (p : Program) (w : World) (k : Nat) : M (List Value) := do
  let some (s, req) := w.pending[k]? | throw s!"no pending request {k}"
  match ← callFn p fuel s!"{s}_replies" [req] [false] with
  | (.list rs, _) => pure rs
  | (v, _) => throw s!"{s}_replies must return a list, returned {v.show}"

/-- Answer pending request `k` with `reply`. -/
def deliver (p : Program) (w : World) (k : Nat) (reply : Value) : M World := do
  let some (s, req) := w.pending[k]? | throw s!"no pending request {k}"
  let w := { w with pending := w.pending.eraseIdx k }
  let (st, finals) ← callFn p fuel s!"on_{s}" [w.st, req, reply, w.ctx] [false, false, false, true]
  pure (collect p { w with st } (finals.getD 3 w.ctx))

def hasFn (p : Program) (f : String) : Bool := (p.findFn f).isSome

/-- Start the stand-in servers that keep state. -/
def startServers (p : Program) (w : World) : M World := do
  let mut servers := []
  for s in p.uses do
    if hasFn p s!"{s}_start" then
      let (srv, _) ← callFn p fuel s!"{s}_start" [] []
      servers := servers ++ [(s, srv)]
  pure { w with servers }

/-- Check a stand-in's reply against its contract. -/
def conforms (p : Program) (s : String) (req reply : Value) : M Unit := do
  unless hasFn p s!"{s}_allows" do return
  match ← callFn p fuel s!"{s}_allows" [req, reply] [false, false] with
  | (.bool true, _) => pure ()
  | _ => throw s!"the stand-in {s} server broke its contract: {reply.show} in reply to {req.show}"

/-- Offer pending request `k` to its stand-in server: the reply, if it answers now. -/
def offer (p : Program) (w : World) (k : Nat) : M (World × Option Value) := do
  let some (s, req) := w.pending[k]? | throw s!"no pending request {k}"
  match w.servers.lookup s with
  | some srv =>
    let (step, _) ← callFn p fuel s!"{s}_handle" [srv, req] [false, false]
    let srv' ← getField step "server"
    let w := { w with servers := w.servers.map fun (n, v) => if n == s then (n, srv') else (n, v) }
    match ← getField step "answered" with
    | .bool true => pure (w, some (← getField step "reply"))
    | _ => pure (w, none)
  | none =>
    if hasFn p s!"{s}_serve" then
      let (reply, _) ← callFn p fuel s!"{s}_serve" [req] [false]
      pure (w, some reply)
    else pure (w, none)

/-- Let the stand-in servers answer what they will, oldest first, until nothing changes. -/
def serveAll (p : Program) (w : World) : M World := do
  let mut w := w
  for _ in [0:100] do
    let mut answered := false
    for k in [0:w.pending.length] do
      let (w', reply) ← offer p w k
      w := w'
      if let some r := reply then
        let some (s, req) := w.pending[k]? | break
        conforms p s req r
        w ← deliver p w k r
        answered := true
        break
    unless answered do break
  pure w

/-- Time passes at the stand-in servers; then they answer what they will. -/
def tickW (p : Program) (w : World) : M World := do
  let mut servers := []
  for (s, srv) in w.servers do
    if hasFn p s!"{s}_tick" then
      let (srv', _) ← callFn p fuel s!"{s}_tick" [srv] [false]
      servers := servers ++ [(s, srv')]
    else servers := servers ++ [(s, srv)]
  serveAll p { w with servers }

end Sprout
