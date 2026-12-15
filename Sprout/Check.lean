import Sprout.Trace
import Std.Data.HashMap

/-!
# Checking promises by exploring reachable states

Starting from launch, breadth first: tap the centre of every button on screen, and
answer every pending server request with every reply its contract allows. The trace to
every state is checked against every promise (see `Sprout.Trace`), and nothing may crash. Each counterexample found is a
shortest one. A promise that isn't broken "holds" in the states explored; it holds in
every reachable state only when exploring finishes under the limit.
-/

namespace Sprout.Check

/-- One step: a tap, or answering pending request `k` with the contract's reply `i`. -/
inductive Event where
  | tap : Pos → Event
  | reply : Nat → Nat → Event
  deriving Inhabited

/-- `x,y` for a tap, `r:k:i` for a reply. -/
def Event.show : Event → String
  | .tap (x, y) => s!"{x},{y}"
  | .reply k i => s!"r:{k}:{i}"

inductive Outcome where
  | broken (events : List Event) (why : String)
  | holds
  deriving Inhabited

structure Report where
  /-- One per promise, in order, with "never crashes" first. -/
  results : List (String × String × Outcome)
  states : Nat
  complete : Bool

def buttonCentres (items : List Value) : List Pos :=
  let rec go : List Value → Int → Int → List Pos
    | [], _, _ => []
    | .button x y w h .. :: rest, ox, oy => (ox + x + w / 2, oy + y + h / 2) :: go rest ox oy
    | .group x y _ _ kids :: rest, ox, oy => go kids (ox + x) (oy + y) ++ go rest ox oy
    | _ :: rest, ox, oy => go rest ox oy
  go items 0 0

/-- A state reached while exploring, how it was reached, and the ids of its pending
requests (in `world.pending`'s order). -/
structure Node where
  world : World
  parent : Nat
  event : Event
  step : Step
  ids : List Nat
  next : Nat
  deriving Inhabited

/-- The step from `w` to `w'`: `kept` are the ids of `w`'s pending requests still
pending, in order; anything after them in `w'.pending` was just sent. -/
def stepTo (p : Program) (w' : World) (did : Did) (kept : List Nat) (next : Nat) :
    Step × List Nat × Nat :=
  let new := w'.pending.drop kept.length
  let sent := new.zipIdx.map fun ((s, r), i) => ({ server := s, body := r, id := next + i } : Request)
  let screen := (view p w'.st).toOption.getD []
  ({ did, sent, screen }, kept ++ sent.map (·.id), next + new.length)

/-- The trace that reached node `k`. -/
def traceTo (nodes : Array Node) (k : Nat) : Trace := Id.run do
  let mut steps : Trace := []
  let mut k := k
  for _ in [0:nodes.size] do
    steps := nodes[k]!.step :: steps
    if k == 0 then break
    k := nodes[k]!.parent
  return steps

def pathOf (nodes : Array Node) (k : Nat) : List Event := Id.run do
  let mut evs : List Event := []
  let mut k := k
  for _ in [0:nodes.size] do
    if k == 0 then break
    evs := nodes[k]!.event :: evs
    k := nodes[k]!.parent
  return evs

def _root_.Sprout.Did.show : Did → String
  | .launch => "launch"
  | .tap (x, y) l => s!"tap {x},{y}" ++ (if l.isEmpty then "" else s!" ({l})")
  | .reply q r => s!"{q.server} replied {r.show} to {q.body.show}"
  | .tick => "tick"

/-- Explore from launch, checking every promise on the trace to each state found. Only
the shortest trace to each state is checked, so a promise that breaks only on a longer
way to a state already seen can be missed: this tier refutes, proofs cover the rest. -/
def check (p : Program) (promises : List Promise) (limit : Nat := 100000) : Report := Id.run do
  let crash := "never_crashes"
  let names : List (String × String) :=
    ("The app never crashes.", crash) :: promises.map fun q => (q.text, q.name)
  let mut found : Std.HashMap String (List Event × String) := {}
  let w0 ← match launchW p with
    | .ok w => pure w
    | .error e =>
      return { results := names.map fun (t, n) =>
                 (t, n, if n == crash then .broken [] s!"launch failed: {e}" else .holds),
               states := 0, complete := true }
  let (s0, ids0, next0) := stepTo p w0 .launch [] 0
  let mut nodes : Array Node := #[⟨w0, 0, .tap (0, 0), s0, ids0, next0⟩]
  let mut seen : Std.HashSet String := ({} : Std.HashSet String).insert w0.show
  let mut i := 0
  while i < nodes.size && found.size < names.length do
    let node := nodes[i]!
    let w := node.world
    let tr := traceTo nodes i
    for q in promises do
      unless found.contains q.name do
        unless q.holds tr do
          let now := tr.now
          found := found.insert q.name (pathOf nodes i,
            s!"the screen shows {now.labels.filter (· != "")} after {now.did.show}")
    -- Every next step: taps, then replies.
    let mut steps : Array (Event × Except String (World × Did × List Nat)) := #[]
    match view p w.st with
    | .error e =>
      unless found.contains crash do
        found := found.insert crash (pathOf nodes i, s!"drawing failed: {e}")
    | .ok items =>
      for pos in buttonCentres items do
        let label := (labelAt items pos).getD ""
        steps := steps.push (.tap pos, (tapW p w pos).map (·, .tap pos label, node.ids))
    for k in [0:w.pending.length] do
      let (srv, req) := w.pending[k]!
      let q : Request := { server := srv, body := req, id := node.ids.getD k 0 }
      match allowedReplies p w k with
      | .error e => steps := steps.push (.reply k 0, .error e)
      | .ok rs =>
        for (r, j) in rs.zipIdx do
          steps := steps.push (.reply k j, (deliver p w k r).map (·, .reply q r, node.ids.eraseIdx k))
    for (ev, result) in steps do
      match result with
      | .error e =>
        unless found.contains crash do
          found := found.insert crash (pathOf nodes i ++ [ev], e)
      | .ok (w', did, kept) =>
        let key := w'.show
        unless seen.contains key do
          if nodes.size < limit then
            seen := seen.insert key
            let (st, ids, next) := stepTo p w' did kept node.next
            nodes := nodes.push ⟨w', i, ev, st, ids, next⟩
    i := i + 1
  return {
    results := names.map fun (t, n) =>
      (t, n, match found.get? n with
        | some (evs, why) => .broken evs why
        | none => .holds)
    states := i
    complete := i == nodes.size && nodes.size < limit }

/-- Follow `events` from launch, as the checker would (`x,y` taps, `r:k:i` replies),
and the trace that results: a counterexample, replayed. -/
def replay (p : Program) (events : List Event) : Except String Trace := do
  let w0 ← launchW p
  let (s0, ids0, next0) := stepTo p w0 .launch [] 0
  let mut w := w0
  let mut ids := ids0
  let mut next := next0
  let mut tr : Trace := [s0]
  for ev in events do
    match ev with
    | .tap pos =>
      let items ← view p w.st
      let label := (labelAt items pos).getD ""
      w ← tapW p w pos
      let (st, ids', next') := stepTo p w (.tap pos label) ids next
      tr := tr ++ [st]; ids := ids'; next := next'
    | .reply k i =>
      let some (srv, req) := w.pending[k]? | throw s!"no pending request {k}"
      let rs ← allowedReplies p w k
      let some r := rs[i]? | throw s!"the contract has no reply {i}"
      let q : Request := { server := srv, body := req, id := ids.getD k 0 }
      w ← deliver p w k r
      let (st, ids', next') := stepTo p w (.reply q r) (ids.eraseIdx k) next
      tr := tr ++ [st]; ids := ids'; next := next'
  return tr

def Event.parse (s : String) : Option Event :=
  match s.splitOn ":" with
  | ["r", k, i] => do pure (.reply (← k.toNat?) (← i.toNat?))
  | _ => match s.splitOn "," with
    | [x, y] => do pure (.tap ((← x.toInt?), (← y.toInt?)))
    | _ => none

/-- Every reachable state, breadth first: each world, its parent and the step from it. -/
def explore (p : Program) (limit : Nat) : Except String (Array (World × Nat × Event)) := do
  let w0 ← launchW p
  let mut worlds : Array (World × Nat × Event) := #[(w0, 0, .tap (0, 0))]
  let mut seen : Std.HashSet String := ({} : Std.HashSet String).insert w0.show
  let mut i := 0
  while i < worlds.size && worlds.size < limit do
    let (w, _, _) := worlds[i]!
    let mut next : Array (Event × World) := #[]
    if let .ok items := view p w.st then
      for pos in buttonCentres items do
        if let .ok w' := tapW p w pos then next := next.push (.tap pos, w')
    for k in [0:w.pending.length] do
      if let .ok rs := allowedReplies p w k then
        for (r, j) in rs.zipIdx do
          if let .ok w' := deliver p w k r then next := next.push (.reply k j, w')
    for (ev, w') in next do
      let key := w'.show
      unless seen.contains key do
        seen := seen.insert key
        worlds := worlds.push (w', i, ev)
    i := i + 1
  return worlds

def pathTo (worlds : Array (World × Nat × Event)) (k : Nat) : List Event := Id.run do
  let mut evs : List Event := []
  let mut k := k
  for _ in [0:worlds.size] do
    if k == 0 then break
    let (_, parent, e) := worlds[k]!
    evs := e :: evs
    k := parent
  return evs

/-- A label with every number replaced by `#`, so "$1,420" and "$0" read the same. -/
def maskNumbers (s : String) : String := Id.run do
  let mut out := ""
  let mut inNum := false
  for c in s.toList do
    if c.isDigit || (inNum && c == ',') then
      unless inNum do out := out.push '#'
      inNum := true
    else
      out := out.push c
      inNum := false
  return out

partial def labels (items : List Value) : List String :=
  items.flatMap fun v => match v with
    | .text _ _ s _ => ["t:" ++ maskNumbers s]
    | .button _ _ _ _ l _ _ _ => ["b:" ++ maskNumbers l]
    | .group _ _ _ _ vs => labels vs
    | _ => []

/-- What makes two screens the same screen: the set of its text and button labels, with
numbers masked. A different balance, a longer list of the same kind of rows, or a
graph's data doesn't make a different screen. -/
def shape (items : List Value) : String :=
  "|".intercalate ((labels items).eraseDups.mergeSort (· ≤ ·))

/-- One state for each distinct screen the app can show, reached by the fewest steps. -/
def screens (p : Program) (limit : Nat) : Except String (List (World × List Event)) := do
  let worlds ← explore p limit
  let mut seen : Std.HashSet String := {}
  let mut out : Array (World × List Event) := #[]
  for k in [0:worlds.size] do
    let (w, _, _) := worlds[k]!
    let key := match view p w.st with
      | .ok items => shape items
      | .error e => s!"error {e}"
    unless seen.contains key do
      seen := seen.insert key
      out := out.push (w, pathTo worlds k)
  return out.toList

end Sprout.Check
