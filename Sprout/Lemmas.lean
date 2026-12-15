import Sprout.Clean
import Sprout.Trace

/-!
# Lemmas for proofs about translated apps

Translated functions (`Sprout.Emit`) are `do` blocks in `Except String`. These lemmas take
them apart: a block that succeeded had every step succeed (`bind_ok`), checked arithmetic
that succeeded stayed in range (`chk_ok_iff`), and a loop that succeeded kept whatever
each pass keeps (`forIn_inv`). Strings are reasoned about through their characters.
-/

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

/-! ## Strings, through their characters -/

/-- A string in capitals, as characters. -/
def up (s : String) : List Char := s.toList.map Char.toUpper

theorem toUpper_toList (s : String) : s.toUpper.toList = up s := by
  simp [String.toUpper, String.toList_map, up]

theorem toUpper_ne_of_head {s t : String} {c d : Char} (hs : s.toList.head? = some c)
    (ht : t.toList.head? = some d) (h : c.toUpper ≠ d) (hd : d.toUpper = d) : s.toUpper ≠ t := by
  intro e
  have := congrArg (fun u => (String.toList u).head?) e
  simp only [toUpper_toList, up, List.head?_map, hs, ht, Option.map_some] at this
  cases this
  exact h rfl

theorem not_startsWith_of_head {s p : String} {c d : Char} (hs : s.toList.head? = some c)
    (hp : p.toList.head? = some d) (h : c.toUpper ≠ d) : s.toUpper.startsWith p = false := by
  rw [String.startsWith_string_eq_false_iff, toUpper_toList]
  intro ⟨t, ht⟩
  have := congrArg List.head? ht
  cases hpl : p.toList with
  | nil => simp [hpl] at hp
  | cons a as =>
    rw [hpl] at hp this
    simp at hp this
    simp only [up, List.head?_map, hs, Option.map_some] at this
    cases this
    exact h hp

theorem head_append {s t : String} {c : Char} (h : s.toList.head? = some c) :
    (s ++ t).toList.head? = some c := by
  rw [String.toList_append]
  cases hs : s.toList with
  | nil => simp [hs] at h
  | cons a as => simp [hs] at h ⊢; exact h

theorem head_toString_int (n : Int) :
    ∃ c, (toString n).toList.head? = some c ∧ (c.isDigit ∨ c = '-') := by
  cases n with
  | ofNat k =>
    have hne := Nat.toDigits_ne_nil (n := k) (b := 10)
    cases hd : Nat.toDigits 10 k with
    | nil => exact absurd hd hne
    | cons a as =>
      refine ⟨a, ?_, Or.inl ?_⟩
      · simp [toString, Int.repr, Nat.toList_repr, hd]
      · exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) (hd ▸ List.mem_cons_self)
  | negSucc k => exact ⟨'-', by simp [toString, Int.repr, String.toList_append], Or.inr rfl⟩

end Sprout.Lemmas
