module

public import Sprout.Clean
public import Sprout.Trace

/-!
# Lemmas for proofs about translated apps

Translated functions (`Sprout.Emit`) are `do` blocks in `Except String`. These lemmas take
them apart: a block that succeeded had every step succeed (`bind_ok`), checked arithmetic
that succeeded stayed in range (`chk_ok_iff`), and a loop that succeeded kept whatever
each pass keeps (`forIn_inv`). Strings are reasoned about through their characters.
-/

@[expose] public section

namespace Sprout.Lemmas

open Clean

theorem bind_ok {α β ε : Type} {m : Except ε α} {f : α → Except ε β} {r : β} :
    (m >>= f) = .ok r ↔ ∃ x, m = .ok x ∧ f x = .ok r := by
  cases m <;> simp [bind, Except.bind]

theorem pure_ok {α ε : Type} {a r : α} : (pure a : Except ε α) = .ok r ↔ r = a := by
  simp [pure, Except.pure, eq_comm]

theorem ok_inj {α ε : Type} {a r : α} : (Except.ok a : Except ε α) = .ok r ↔ r = a := by
  simp [eq_comm]

@[simp] theorem chk_ok_iff {n m : Int} : chk n = .ok m ↔ m = n ∧ intMin ≤ n ∧ n ≤ intMax := by
  unfold chk
  by_cases h : intMin ≤ n ∧ n ≤ intMax
  · simp [h, eq_comm]
  · rw [if_neg h]
    constructor
    · intro e; cases e
    · intro ⟨_, h'⟩; exact absurd h' h

@[simp] theorem sdiv_ok_iff {a b m : Int} :
    sdiv a b = .ok m ↔ m = a.tdiv b ∧ b ≠ 0 ∧ intMin ≤ a.tdiv b ∧ a.tdiv b ≤ intMax := by
  unfold sdiv
  by_cases hb : b = 0
  · simp [hb]
  · simp only [hb, ite_false, chk_ok_iff]; simp [hb]

@[simp] theorem smod_ok_iff {a b m : Int} :
    smod a b = .ok m ↔ m = a.tmod b ∧ b ≠ 0 ∧ intMin ≤ a.tmod b ∧ a.tmod b ≤ intMax := by
  unfold smod
  by_cases hb : b = 0
  · simp [hb]
  · simp only [hb, ite_false, chk_ok_iff]; simp [hb]

/-- What every pass of a loop keeps, the loop keeps. -/
theorem forIn_inv {α σ ε : Type} (P : σ → Prop) :
    ∀ (xs : List α) (init : σ) (f : α → σ → Except ε (ForInStep σ)) (r : σ),
      P init → (∀ x ∈ xs, ∀ s, P s → ∀ t, f x s = .ok t → P (match t with
        | .done b => b | .yield b => b)) →
      forIn xs init f = .ok r → P r
  | [], init, f, r, h0, _, h => by
    simp [pure, Except.pure] at h; subst h; exact h0
  | x :: xs, init, f, r, h0, hs, h => by
    rw [List.forIn_cons] at h
    rcases bind_ok.mp h with ⟨t, ht, hr⟩
    have := hs x (List.mem_cons_self) init h0 t ht
    cases t with
    | done b => simp [pure, Except.pure] at hr; subst hr; exact this
    | yield b =>
      exact forIn_inv P xs b f r this (fun y hy => hs y (List.mem_cons_of_mem _ hy)) hr

/-- A loop that gets through `xs` ends with what holds after all of it (`P`), where each
pass extends what holds so far; one that stops early ends with `Q`. -/
theorem forIn_prefix {α σ ε : Type} (P : List α → σ → Prop) (Q : σ → Prop)
    {f : α → σ → Except ε (ForInStep σ)}
    (hstep : ∀ pre x s t, P pre s → f x s = .ok t →
      match t with | .yield b => P (pre ++ [x]) b | .done b => Q b) :
    ∀ (xs pre : List α) (init r : σ), P pre init → forIn xs init f = .ok r →
      P (pre ++ xs) r ∨ Q r
  | [], pre, init, r, h0, h => by
    simp [pure, Except.pure] at h; subst h; simpa using Or.inl h0
  | x :: xs, pre, init, r, h0, h => by
    rw [List.forIn_cons] at h
    rcases bind_ok.mp h with ⟨t, ht, hr⟩
    have hs := hstep pre x init t h0 ht
    cases t with
    | done b => simp [pure, Except.pure] at hr; subst hr; exact Or.inr hs
    | yield b => simpa using forIn_prefix P Q hstep xs (pre ++ [x]) b r hs hr

/-- A loop over `xs ++ [x]` whose body never stops early is the loop over `xs`, then `x`. -/
theorem forIn_snoc {α σ ε : Type} {f : α → σ → Except ε (ForInStep σ)}
    (hf : ∀ x s t, f x s = .ok t → ∃ b, t = .yield b) (x : α) :
    ∀ (xs : List α) (init r : σ), forIn (xs ++ [x]) init f = .ok r →
      ∃ m, forIn xs init f = .ok m ∧ f x m = .ok (.yield r)
  | [], init, r, h => by
    rw [List.nil_append, List.forIn_cons] at h
    rcases bind_ok.mp h with ⟨t, ht, hr⟩
    obtain ⟨b, rfl⟩ := hf _ _ _ ht
    simp [pure, Except.pure] at hr; subst hr
    exact ⟨init, by simp [pure, Except.pure], ht⟩
  | y :: ys, init, r, h => by
    rw [List.cons_append, List.forIn_cons] at h
    rcases bind_ok.mp h with ⟨t, ht, hr⟩
    obtain ⟨b, rfl⟩ := hf _ _ _ ht
    obtain ⟨m, hm, hx⟩ := forIn_snoc hf x ys b r hr
    exact ⟨m, by rw [List.forIn_cons]; exact bind_ok.mpr ⟨_, ht, hm⟩, hx⟩

end Sprout.Lemmas
