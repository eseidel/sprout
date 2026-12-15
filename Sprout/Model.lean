module

public import Sprout.Clean
public import Sprout.Trace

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

@[expose] public section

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

/-- A request in the trace that has had no reply is one the platform still holds. -/
theorem Run.pending {tr : Trace} {w : World S Q} (h : a.Run tr w) :
    ∀ q ∈ tr.sentTo a.server, tr.replyTo q = none →
      ∃ id q', (id, q') ∈ w.pending ∧ q = { server := a.server, body := a.req q', id } := by
  have sent : ∀ (w : World S Q) st qs, ∀ q ∈ (a.send w st qs).2, ∃ id q',
      (id, q') ∈ (a.send w st qs).1.pending ∧ q = { server := a.server, body := a.req q', id } := by
    intro w st qs q hq
    simp only [Model.send, List.mem_map] at hq ⊢
    obtain ⟨⟨id, q'⟩, hm, rfl⟩ := hq
    exact ⟨id, q', List.mem_append_right _ (List.mem_map.mpr hm), rfl⟩
  have kept : ∀ (w : World S Q) st qs x, x ∈ w.pending → x ∈ (a.send w st qs).1.pending := by
    intro w st qs x hx; exact List.mem_append_left _ hx
  have split : ∀ (tr : Trace) (s : Step) q, q ∈ Trace.sentTo (tr ++ [s]) a.server →
      Trace.replyTo (tr ++ [s]) q = none →
      (q ∈ tr.sentTo a.server ∧ tr.replyTo q = none ∧ Trace.replyTo [s] q = none) ∨ q ∈ s.sent := by
    intro tr s q hq hr
    simp only [Trace.replyTo, List.findSome?_append, Option.or_eq_none_iff] at hr ⊢
    simp only [Trace.sentTo, List.flatMap_append, List.mem_append] at hq ⊢
    rcases hq with hq | hq
    · exact Or.inl ⟨hq, hr.1, hr.2⟩
    · simp at hq; exact Or.inr hq.1
  induction h with
  | start hs =>
    simp only [Model.start, bind, Except.bind] at hs
    split at hs <;> try contradiction
    split at hs <;> try contradiction
    cases hs
    intro q hq _
    simp [Trace.sentTo] at hq
    exact sent _ _ _ q hq.1
  | tap pos _ ht ih =>
    intro q hq hr
    simp only [Model.tap, bind, Except.bind] at ht
    split at ht <;> try contradiction
    split at ht
    · cases ht
      rcases split _ _ _ hq hr with ⟨h1, h2, _⟩ | h
      · exact ih q h1 h2
      · cases h
    · split at ht <;> try contradiction
      split at ht <;> try contradiction
      cases ht
      rcases split _ _ _ hq hr with ⟨h1, h2, _⟩ | h
      · obtain ⟨id, q', hm, e⟩ := ih q h1 h2
        exact ⟨id, q', kept _ _ _ _ hm, e⟩
      · exact sent _ _ _ q h
  | answer k r _ _ ha ih =>
    intro q hq hr
    simp only [Model.answer, bind, Except.bind] at ha
    split at ha <;> try contradiction
    rename_i id₀ q₀ hk
    split at ha <;> try contradiction
    split at ha <;> try contradiction
    cases ha
    rcases split _ _ _ hq hr with ⟨h1, h2, h3⟩ | h
    · obtain ⟨id, q', hm, e⟩ := ih q h1 h2
      refine ⟨id, q', kept _ _ _ _ ?_, e⟩
      rw [List.mem_eraseIdx_iff_getElem?]
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
      refine ⟨j, ?_, hj⟩
      rintro rfl
      rw [hk] at hj; cases hj
      subst e
      simp [Trace.replyTo] at h3
    · exact sent _ _ _ q h

/-- A promise about the screen alone that every screen `view` can draw meets is kept. -/
theorem keeps_of_screens (p : Promise) (P : List Value → Bool)
    (hp : ∀ tr, p.holds tr = P tr.now.screen)
    (hv : ∀ st items, a.view st = .ok items → P (a.screen items) = true) : a.Keeps p := by
  intro tr w h
  obtain ⟨items, hi, hs⟩ := Run.screen a h
  rw [hp, hs]
  exact hv _ _ hi

/-! ## Counterexamples

A run given as its events, played from launch. A promise that fails at the end of a
played run is refuted: `not_keeps`. -/

/-- One event after launch: a tap, or the server answering pending request `k` with `r`. -/
inductive Event (R : Type) where
  | tap (pos : Pos)
  | answer (k : Nat) (r : R)

/-- Does the server's contract allow `r` in answer to pending request `k`? -/
def allowed (w : World S Q) (k : Nat) (r : R) : Bool :=
  match w.pending[k]? with
  | some (_, q) => match a.allows q r with
    | .ok true => true
    | _ => false
  | none => false

theorem allowed_iff {w : World S Q} {k : Nat} {r : R} (h : a.allowed w k r = true) : a.Allowed w k r := by
  unfold allowed at h
  split at h
  · rename_i id q hp
    split at h
    · exact ⟨id, q, hp, by assumption⟩
    · contradiction
  · contradiction

/-- Play events on from trace `tr` in world `w`. -/
def playFrom : Trace → World S Q → List (Event R) → Except String (Trace × World S Q)
  | tr, w, [] => .ok (tr, w)
  | tr, w, .tap pos :: rest => do
    let (w', s) ← a.tap w pos
    playFrom (tr ++ [s]) w' rest
  | tr, w, .answer k r :: rest => do
    if a.allowed w k r then
      let (w', s) ← a.answer w k r
      playFrom (tr ++ [s]) w' rest
    else throw "not allowed"

/-- Launch, then play `evs`. -/
def play (evs : List (Event R)) : Except String (Trace × World S Q) := do
  let (w, s) ← a.start
  a.playFrom [s] w evs

theorem playFrom_run : ∀ (evs : List (Event R)) (tr : Trace) (w : World S Q) tr' w',
    a.Run tr w → a.playFrom tr w evs = .ok (tr', w') → a.Run tr' w'
  | [], tr, w, tr', w', h, hp => by
    simp only [playFrom, Except.ok.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp; exact h
  | .tap pos :: rest, tr, w, tr', w', h, hp => by
    simp only [playFrom, bind, Except.bind] at hp
    split at hp
    · contradiction
    · rename_i x hx
      exact playFrom_run rest _ _ _ _ (.tap pos h hx) hp
  | .answer k r :: rest, tr, w, tr', w', h, hp => by
    simp only [playFrom, bind, Except.bind] at hp
    split at hp
    · rename_i hal
      split at hp
      · contradiction
      · rename_i x hx
        exact playFrom_run rest _ _ _ _ (.answer k r h (a.allowed_iff hal) hx) hp
    · contradiction

theorem play_run {evs : List (Event R)} {tr : Trace} {w : World S Q}
    (h : a.play evs = .ok (tr, w)) : a.Run tr w := by
  simp only [play, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i x hx
    exact a.playFrom_run evs _ _ _ _ (.start hx) h

/-- Promise `p` fails at the end of run `evs`. -/
def breaks (p : Promise) (evs : List (Event R)) : Bool :=
  match a.play evs with
  | .ok (tr, _) => !p.holds tr
  | .error _ => false

theorem not_keeps {p : Promise} {evs : List (Event R)} (h : a.breaks p evs = true) : ¬ a.Keeps p := by
  intro hk
  unfold breaks at h
  split at h
  · rename_i tr w hp
    have := hk tr w (a.play_run hp)
    simp [this] at h
  · contradiction

/-- Did it fail? -/
def failed {α : Type} : Except String α → Bool
  | .ok _ => false
  | .error _ => true

/-- After run `evs`, event `e` (a tap, or a reply the contract allows) crashes the app. -/
def crashes (evs : List (Event R)) (e : Event R) : Bool :=
  match a.play evs with
  | .ok (_, w) => (match e with
    | .tap pos => failed (a.tap w pos)
    | .answer k r => a.allowed w k r && failed (a.answer w k r))
  | .error _ => false

theorem not_neverCrashes {evs : List (Event R)} {e : Event R} (h : a.crashes evs e = true) :
    ¬ a.NeverCrashes := by
  intro ⟨_, hall⟩
  unfold crashes at h
  split at h
  · rename_i tr w hp
    have hw := hall tr w (a.play_run hp)
    cases e with
    | tap pos =>
      obtain ⟨x, hx⟩ := hw.1 pos
      simp only at h
      rw [hx] at h
      simp [failed] at h
    | answer k r =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨hal, he⟩ := h
      obtain ⟨x, hx⟩ := hw.2 k r (a.allowed_iff hal)
      rw [hx] at he
      simp [failed] at he
  · contradiction

end Model

end Sprout
