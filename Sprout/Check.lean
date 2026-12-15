import Sprout.App
import Std.Data.HashMap

/-!
# Checking promises by exploring reachable states

Starting from launch, breadth first: tap the centre of every button on screen, and
answer every pending server request with every reply its contract allows. Every state is
checked against every promise, and nothing may crash. Each counterexample found is a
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

def check (p : Program) (limit : Nat := 100000) : Report := Id.run do
  let crash := "never_crashes"
  let names : List (String × String) := ("The app never crashes.", crash) :: p.promises
  let mut found : Std.HashMap String (List Event × String) := {}
  let w0 ← match launchW p with
    | .ok w => pure w
    | .error e =>
      return { results := names.map fun (t, n) =>
                 (t, n, if n == crash then .broken [] s!"launch failed: {e}" else .holds),
               states := 0, complete := true }
  let mut worlds : Array (World × Nat × Event) := #[(w0, 0, .tap (0, 0))]
  let mut seen : Std.HashSet String := ({} : Std.HashSet String).insert w0.show
  let path := fun (worlds : Array (World × Nat × Event)) (k : Nat) => Id.run do
    let mut evs : List Event := []
    let mut k := k
    for _ in [0:worlds.size] do
      if k == 0 then break
      let (_, parent, e) := worlds[k]!
      evs := e :: evs
      k := parent
    return evs
  let mut i := 0
  while i < worlds.size && found.size < names.length do
    let (w, _, _) := worlds[i]!
    for (_, n) in p.promises do
      unless found.contains n do
        match callFn p fuel n [w.st] [false] with
        | .ok (.bool true, _) => pure ()
        | .ok _ => found := found.insert n (path worlds i, s!"false in {w.show}")
        | .error e => found := found.insert n (path worlds i, s!"crashed: {e}")
    -- Every next step: taps, then replies.
    let mut steps : Array (Event × Except String World) := #[]
    match view p w.st with
    | .error e =>
      unless found.contains crash do
        found := found.insert crash (path worlds i, s!"drawing failed: {e}")
    | .ok items =>
      for pos in buttonCentres items do
        steps := steps.push (.tap pos, tapW p w pos)
    for k in [0:w.pending.length] do
      match allowedReplies p w k with
      | .error e => steps := steps.push (.reply k 0, .error e)
      | .ok rs =>
        for (r, j) in rs.zipIdx do
          steps := steps.push (.reply k j, deliver p w k r)
    for (ev, result) in steps do
      match result with
      | .error e =>
        unless found.contains crash do
          found := found.insert crash (path worlds i ++ [ev], e)
      | .ok w' =>
        let key := w'.show
        unless seen.contains key do
          if worlds.size < limit then
            seen := seen.insert key
            worlds := worlds.push (w', i, ev)
    i := i + 1
  return {
    results := names.map fun (t, n) =>
      (t, n, match found.get? n with
        | some (evs, why) => .broken evs why
        | none => .holds)
    states := i
    complete := i == worlds.size && worlds.size < limit }

end Sprout.Check
