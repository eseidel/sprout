import Sprout.Lemmas

/-! # Strings, through their characters, for proofs about what screens say -/

namespace Sprout.Lemmas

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
