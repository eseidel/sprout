import apps.bank.Promises

/-! # Every app's promises, by app (its directory under `apps/`)

An app's promises are in `apps/<app>/Promises.lean`: predicates over everything
observable that has happened (`Sprout.Trace`), written in Lean. Import each app's file
here and add it to `forApp`.
-/

open Sprout

def Promises.forApp : String → List Promise
  | "bank" => Promises.Bank.all
  | _ => []
