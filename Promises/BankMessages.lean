import Sprout.Trace

/-! # Bank, messages style (apps/bank-messages): its promises -/

namespace Promises.BankMessages
open Sprout

def balanceNeverNegative : Promise where
  text := "The balance never goes negative."
  name := "balance_never_negative"
  holds tr := (tr.now.amountsAfter "BALANCE").all (0 ≤ ·)

/-- The balance shown after each step, where one is shown. -/
def balances (tr : Trace) : List (Step × Option Int) := tr.map fun s => (s, s.amountAfter "BALANCE")

/-- Undoing gives back at most what the last payment took: the money returned by undos
since the last payment never exceeds the drop in balance that payment made. -/
def undoNeverOverpays : Promise where
  text := "Undo never gives back more than was paid."
  name := "undo_never_overpays"
  holds tr :=
    -- (last balance shown, refundable left, a payment's new balance is due, ok so far)
    let (_, _, _, ok) := tr.foldl (init := ((none : Option Int), (0 : Int), false, true))
      fun (last, credit, paying, ok) s =>
        let paying := paying || s.tapped == some "OK"
        match s.amountAfter "BALANCE", last with
        | some b, some l =>
          if paying then (some b, max 0 (l - b), false, ok)
          else if s.tapped == some "UNDO" then
            (some b, credit - (b - l), false, ok && b - l ≤ credit)
          else (some b, credit, false, ok)
        | some b, none => (some b, 0, false, ok)
        | none, _ => (last, credit, paying, ok)
    ok

def amountInRange : Promise where
  text := "The amount to pay is always between $5 and $100."
  name := "amount_in_range"
  holds tr := tr.now.labels.all fun l =>
    !l.endsWith "?" || match dollarsOf? (l.dropEnd 1).toString with
      | some n => 5 ≤ n && n ≤ 100
      | none => true

def all : List Promise := [balanceNeverNegative, undoNeverOverpays, amountInRange]

end Promises.BankMessages
