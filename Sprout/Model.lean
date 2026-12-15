import Sprout.Clean
import Sprout.Trace

/-!
# The platform's semantics, for proofs

What the platform does with a translated app (`Sprout.Emit`): it launches it, and from
then on, any number of times in any order, either the user taps anywhere on the screen,
or the server answers one of the app's pending requests with any reply its contract
allows (`<server>_allows`). `Run tr w` says the app can produce trace `tr` (the same
`Step`s promises read, `Sprout.Trace`) and end in world `w`.

An app keeps a promise when the promise holds of every trace it can produce
(`Model.Keeps`). It never crashes when launching works and, in every world it can reach,
every tap and every allowed reply works too (`Model.NeverCrashes`).

This is a model of the platform, in Lean. A proof about it trusts that the translation
matches the interpreter (checked by `serve --diff`) and that the interpreter matches the
platform. It says nothing about a compiled binary.
-/

namespace Sprout

open Clean

/-- A translated app that uses one server: states `S`, button actions `M`, requests `Q`
and replies `R`. Each step returns the new state and the requests sent, in order. -/
structure Model (S M Q R : Type) where
  server : String
  init : Except String (S × List Q)
  view : S → Except String (List (Item M))
  update : S → M → Except String (S × List Q)
  reply : S → Q → R → Except String (S × List Q)
  /-- The server's contract: may it send reply `r` to request `q`? -/
  allows : Q → R → Except String Bool
  msg : M → Value
  req : Q → Value
  rep : R → Value

namespace Model

variable {S M Q R : Type} (a : Model S M Q R)

/-- What the platform keeps: the app's state, its requests not yet answered (each with
its number, oldest first) and the next request's number. -/
structure World (S Q : Type) where
  st : S
  pending : List (Nat × Q)
  next : Nat

def screen (items : List (Item M)) : List Value := items.map (Item.toValue a.msg)

/-- Send requests `qs` from world `w`. -/
def send (w : World S Q) (st : S) (qs : List Q) : World S Q × List Request :=
  let numbered := qs.zipIdx.map fun (q, i) => (w.next + i, q)
  ({ st, pending := w.pending ++ numbered, next := w.next + qs.length },
   numbered.map fun (id, q) => { server := a.server, body := a.req q, id })

/-- Launch. -/
def start : Except String (World S Q × Step) := do
  let (st, qs) ← a.init
  let items ← a.view st
  let (w, sent) := a.send ⟨st, [], 0⟩ st qs
  pure (w, { did := .launch, sent, screen := a.screen items })

/-- A tap at `pos`: the topmost button under it, if any, goes to `update`. -/
def tap (w : World S Q) (pos : Pos) : Except String (World S Q × Step) := do
  let items ← a.view w.st
  let label := (labelAt (a.screen items) pos).getD ""
  match Clean.listHit items pos with
  | none => pure (w, { did := .tap pos label, sent := [], screen := a.screen items })
  | some m =>
    let (st, qs) ← a.update w.st m
    let items' ← a.view st
    let (w', sent) := a.send w st qs
    pure (w', { did := .tap pos label, sent, screen := a.screen items' })

/-- The server answers pending request `k` with `r`. -/
def answer (w : World S Q) (k : Nat) (r : R) : Except String (World S Q × Step) := do
  let some (id, q) := w.pending[k]? | throw s!"no pending request {k}"
  let w := { w with pending := w.pending.eraseIdx k }
  let (st, qs) ← a.reply w.st q r
  let items ← a.view st
  let (w', sent) := a.send w st qs
  pure (w', { did := .reply { server := a.server, body := a.req q, id } (a.rep r), sent,
              screen := a.screen items })

/-- The server may send `r` in answer to pending request `k`. -/
def Allowed (w : World S Q) (k : Nat) (r : R) : Prop :=
  ∃ id q, w.pending[k]? = some (id, q) ∧ a.allows q r = .ok true

/-- The app can produce trace `tr`, ending in world `w`. -/
inductive Run : Trace → World S Q → Prop
  | start {w s} : a.start = .ok (w, s) → Run [s] w
  | tap {tr w w' s} (pos : Pos) : Run tr w → a.tap w pos = .ok (w', s) → Run (tr ++ [s]) w'
  | answer {tr w w' s} (k : Nat) (r : R) :
      Run tr w → a.Allowed w k r → a.answer w k r = .ok (w', s) → Run (tr ++ [s]) w'

/-- The app keeps promise `p`: it holds of every trace the app can produce. -/
def Keeps (p : Promise) : Prop := ∀ tr w, a.Run tr w → p.holds tr = true

/-- Launching works, and in every world the app can reach, every tap and every reply the
contract allows works too. -/
def NeverCrashes : Prop :=
  (∃ x, a.start = .ok x) ∧
  ∀ tr w, a.Run tr w →
    (∀ pos, ∃ x, a.tap w pos = .ok x) ∧
    (∀ k r, a.Allowed w k r → ∃ x, a.answer w k r = .ok x)

/-! ## Reasoning about runs -/

theorem send_st (w : World S Q) (st : S) (qs : List Q) : (a.send w st qs).1.st = st := rfl

/-- After any run, the screen is what `view` draws for the state the app is in. -/
theorem Run.screen {tr : Trace} {w : World S Q} (h : a.Run tr w) :
    ∃ items, a.view w.st = .ok items ∧ tr.now.screen = a.screen items := by
  induction h with
  | start hs =>
    simp only [Model.start, bind, Except.bind] at hs
    split at hs <;> try contradiction
    split at hs <;> try contradiction
    rename_i items hv
    cases hs
    exact ⟨items, hv, rfl⟩
  | tap pos _ ht _ =>
    simp only [Model.tap, bind, Except.bind] at ht
    split at ht <;> try contradiction
    rename_i items hv
    split at ht
    · cases ht
      exact ⟨items, hv, by simp [Trace.now]⟩
    · split at ht <;> try contradiction
      split at ht <;> try contradiction
      rename_i items' hv'
      cases ht
      exact ⟨items', hv', by simp [Trace.now]⟩
  | answer k r _ _ ha _ =>
    simp only [Model.answer, bind, Except.bind] at ha
    split at ha <;> try contradiction
    split at ha <;> try contradiction
    split at ha <;> try contradiction
    rename_i items hv
    cases ha
    exact ⟨items, hv, by simp [Trace.now]⟩

/-- A promise about the screen alone that every screen `view` can draw meets is kept. -/
theorem keeps_of_screens (p : Promise) (P : List Value → Bool)
    (hp : ∀ tr, p.holds tr = P tr.now.screen)
    (hv : ∀ st items, a.view st = .ok items → P (a.screen items) = true) : a.Keeps p := by
  intro tr w h
  obtain ⟨items, hi, hs⟩ := Run.screen a h
  rw [hp, hs]
  exact hv _ _ hi

end Model

end Sprout
