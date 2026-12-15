import Proofs.Bank.Model

/-! # Bank: what is proved, for every sequence of taps -/

namespace Proofs.Bank
open Sprout Sprout.Clean

/-- What stays true of the state: the balance never goes negative, the last payment
can be refunded without exceeding the opening balance, and the amount is a multiple of
$5 from $5 to $100. -/
def Inv (st : State) : Prop :=
  0 ≤ st.balance ∧ 0 ≤ st.last ∧ st.balance + st.last ≤ 1234 ∧
    5 ≤ st.amount ∧ st.amount ≤ 100 ∧ st.amount % 5 = 0

theorem update_inv (st : State) (m : Msg) (h : Inv st) :
    ∃ st', update st m = .ok st' ∧ Inv st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases m <;> simp only [update] <;> (repeat' split) <;>
    simp (disch := omega) [chk_ok, Inv, bind, Except.bind, pure, Except.pure]
  all_goals (simp_all; try omega)

/- Money shows as at most six characters ("$1,234") for every balance the app can reach.
Checked by running `dollars` on all 1,235 values. -/
set_option maxRecDepth 100000 in
theorem dollars_small_nat : ∀ k : Nat, k < 1235 →
    ((dollars (k : Int)).toOption.map (fun s => decide (s.length ≤ 6))) = some true := by
  decide

theorem dollars_ok {n : Int} (h0 : 0 ≤ n) (h1 : n ≤ 1234) :
    ∃ s, dollars n = .ok s ∧ s.length ≤ 6 := by
  have := dollars_small_nat n.toNat (by omega)
  rw [Int.toNat_of_nonneg h0] at this
  cases hd : dollars n with
  | error e => simp [hd, Except.toOption] at this
  | ok s => exact ⟨s, rfl, by simpa [hd, Except.toOption] using this⟩

theorem centered_ok (y : Int) (s : String) (h : s.length ≤ 12) :
    centered y s = .ok (Item.text ((48 - (4 * (s.length : Int) - 1)) / 2) y s Color.black) := by
  have e : (48 - (4 * (s.length : Int) - 1)).tdiv 2 = (48 - (4 * (s.length : Int) - 1)) / 2 :=
    Int.tdiv_eq_ediv_of_nonneg (by omega)
  simp (disch := omega) [centered, chk_ok, sdiv, e, bind, Except.bind, pure, Except.pure]

/-- Drawing never fails from a valid state. -/
theorem view_ok (st : State) (h : Inv st) : ∃ items, view st = .ok items := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨sb, hb, hbl⟩ := dollars_ok (n := st.balance) h1 (by omega)
  obtain ⟨sl, hl, hll⟩ := dollars_ok (n := st.last) h2 (by omega)
  obtain ⟨sa, ha, hal⟩ := dollars_ok (n := st.amount) (by omega) (by omega)
  have c1 := centered_ok 70 "BANK" (by decide)
  have c2 := centered_ok 62 "BALANCE" (by decide)
  have c3 := centered_ok 54 sb (by omega)
  have lLast : "LAST ".length = 5 := by decide
  have lQ : "?".length = 1 := by decide
  have c4 := centered_ok 40 ("LAST " ++ sl) (by simp only [String.length_append, lLast]; omega)
  have c5 := centered_ok 72 "PAY" (by decide)
  have c6 := centered_ok 65 (sa ++ "?") (by simp only [String.length_append, lQ]; omega)
  simp only [view]
  (repeat' split) <;>
    simp [hb, hl, ha, c1, c2, c3, c4, c5, c6, bind, Except.bind, pure, Except.pure]

theorem init_inv : ∃ st, init = .ok st ∧ Inv st :=
  ⟨_, rfl, by simp [Inv]⟩

theorem tap_inv (st : State) (h : Inv st) (p : Pos) :
    ∃ st', tapMsg view update st p = .ok st' ∧ Inv st' := by
  obtain ⟨items, hv⟩ := view_ok st h
  simp only [tapMsg, hv, bind, Except.bind]
  split
  · exact ⟨st, rfl, h⟩
  · exact update_inv st _ h

theorem taps_inv (st : State) (h : Inv st) (ps : List Pos) :
    ∃ st', tapsMsg view update st ps = .ok st' ∧ Inv st' := by
  induction ps generalizing st with
  | nil => exact ⟨st, rfl, h⟩
  | cons p ps ih =>
    obtain ⟨st1, h1, i1⟩ := tap_inv st h p
    simp only [tapsMsg, h1, bind, Except.bind]
    exact ih st1 i1

/-- **Bank, for every sequence of taps:** it never crashes (no overflow, no failed
drawing), the balance never goes negative, and undo can never push it past the
opening balance. -/
theorem bank_safe (ps : List Pos) :
    ∃ st, (do tapsMsg view update (← init) ps) = .ok st ∧ Inv st := by
  obtain ⟨st0, h0, i0⟩ := init_inv
  simp only [h0, bind, Except.bind]
  exact taps_inv st0 i0 ps

/-! ## The app's promises (from promises.sprout), for every sequence of taps

Each theorem is named `promise_<fn>` after the promise it proves; the checker matches
them by name. -/

/-- A promise holds after every sequence of taps from launch. -/
def Always (f : State → Except String Bool) : Prop :=
  ∀ ps : List Pos, ∃ st, (do tapsMsg view update (← init) ps) = .ok st ∧ f st = .ok true

theorem always_of_inv (f : State → Except String Bool) (h : ∀ st, Inv st → f st = .ok true) :
    Always f := fun ps => by
  obtain ⟨st, h1, h2⟩ := bank_safe ps
  exact ⟨st, h1, h st h2⟩

theorem promise_never_crashes (ps : List Pos) :
    ∃ st, (do tapsMsg view update (← init) ps) = .ok st :=
  let ⟨st, h, _⟩ := bank_safe ps; ⟨st, h⟩

theorem promise_balance_never_negative : Always balance_never_negative :=
  always_of_inv _ fun st ⟨h1, _⟩ => by simp [balance_never_negative, h1, pure, Except.pure]

theorem promise_undo_never_overpays : Always undo_never_overpays :=
  always_of_inv _ fun st ⟨h1, h2, h3, _⟩ => by
    simp (disch := omega) [undo_never_overpays, chk_ok, h3, bind, Except.bind, pure, Except.pure]

theorem promise_amount_in_range : Always amount_in_range :=
  always_of_inv _ fun st ⟨_, _, _, h4, h5, _⟩ => by
    simp [amount_in_range, h4, h5, pure, Except.pure]

end Proofs.Bank
