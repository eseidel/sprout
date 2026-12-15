import Sprout.Trace

/-! # Bank, first version (apps/bank-v1): its promises -/

namespace Promises.BankV1
open Sprout

def neverOverspend : Promise where
  text := "You can never spend more money than you have."
  name := "never_overspend"
  holds tr := (tr.now.amountsAfter "BALANCE").all (0 ≤ ·)

def all : List Promise := [neverOverspend]

end Promises.BankV1
