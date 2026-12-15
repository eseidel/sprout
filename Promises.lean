import Promises.Bank
import Promises.BankMessages
import Promises.BankV1

/-! # Every app's promises, by app (its directory under `apps/`)

A promise is a predicate over everything observable that has happened (`Sprout.Trace`),
written in Lean. Add an app's promises in `Promises/<App>.lean` and list them here.
-/

open Sprout

def Promises.forApp : String → List Promise
  | "bank" => Promises.Bank.all
  | "bank-messages" => Promises.BankMessages.all
  | "bank-v1" => Promises.BankV1.all
  | _ => []
