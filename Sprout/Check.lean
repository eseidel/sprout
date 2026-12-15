import Sprout.App
import Std.Data.HashMap

/-!
# Checking promises by exploring every reachable state

Starting from `init`, tap the centre of every button on screen, breadth first, until the
reachable states run out or the limit is hit. Every state is checked against every
promise, and every tap must not crash. Breadth first means each counterexample found is
a shortest one.

This finds broken promises quickly. It proves a promise only when it explores every
reachable state; otherwise a promise "holds so far", and proving it is a separate step.
-/

namespace Sprout.Check

inductive Outcome where
  /-- Broken after these taps. `why` says how. -/
  | broken (taps : List Pos) (why : String)
  /-- Held in every state explored. -/
  | holds
  deriving Inhabited

structure Report where
  /-- One per promise, in order, plus "never crashes" first. -/
  results : List (String × String × Outcome)
  states : Nat
  /-- Every reachable state was explored. -/
  complete : Bool

def buttonCentres (items : List Value) : List Pos :=
  let rec go : List Value → Int → Int → List Pos
    | [], _, _ => []
    | .button x y w h .. :: rest, ox, oy => (ox + x + w / 2, oy + y + h / 2) :: go rest ox oy
    | .group x y _ _ kids :: rest, ox, oy => go kids (ox + x) (oy + y) ++ go rest ox oy
    | _ :: rest, ox, oy => go rest ox oy
  go items 0 0

def check (p : Program) (limit : Nat := 200000) : Report := Id.run do
  let crashName := "never_crashes"
  let names : List (String × String) := ("The app never crashes.", crashName) :: p.promises
  let mut found : Std.HashMap String (List Pos × String) := {}
  let st0 ← match launch p with
    | .ok v => pure v
    | .error e =>
      return { results := names.map fun (t, n) =>
                 (t, n, if n == crashName then .broken [] s!"init failed: {e}" else .holds),
               states := 0, complete := true }
  -- Each state remembers its parent and the tap that reached it.
  let mut states : Array (Value × Nat × Pos) := #[(st0, 0, (0, 0))]
  let mut seen : Std.HashSet String := ({} : Std.HashSet String).insert st0.show
  let mut i := 0
  let path := fun (states : Array (Value × Nat × Pos)) (k : Nat) => Id.run do
    let mut taps : List Pos := []
    let mut k := k
    for _ in [0:states.size] do
      if k == 0 then break
      let (_, parent, pos) := states[k]!
      taps := pos :: taps
      k := parent
    return taps
  while i < states.size && found.size < names.length do
    let (st, _, _) := states[i]!
    for (_, n) in p.promises do
      unless found.contains n do
        match callFn p fuel n [st] [false] with
        | .ok (.bool true, _) => pure ()
        | .ok (_, _) => found := found.insert n (path states i, s!"false in state {st.show}")
        | .error e => found := found.insert n (path states i, s!"crashed: {e}")
    match view p st with
    | .error e =>
      unless found.contains crashName do
        found := found.insert crashName (path states i, s!"drawing failed: {e}")
    | .ok items =>
      for pos in buttonCentres items do
        match tap p st pos with
        | .error e =>
          unless found.contains crashName do
            found := found.insert crashName (path states i ++ [pos], e)
        | .ok st' =>
          let key := st'.show
          unless seen.contains key do
            if states.size < limit then
              seen := seen.insert key
              states := states.push (st', i, pos)
    i := i + 1
  let complete := i == states.size && states.size < limit
  return {
    results := names.map fun (t, n) =>
      (t, n, match found.get? n with
        | some (taps, why) => .broken taps why
        | none => .holds)
    states := i
    complete }

end Sprout.Check
