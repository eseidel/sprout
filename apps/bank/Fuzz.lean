import apps.bank.Model
import apps.bank.Promises
import Sprout.Check
import Sprout.Diff

/-! # Bank: looking for counterexamples among every reply the contract allows

The checker tries only the contract's example replies. Proofs cover every reply the
contract allows (`bank_allows`), which is far more: any days, any amounts, any number of
transactions, a bank whose day goes backwards. This runs the translated app on random
taps and random allowed replies, and evaluates every promise on every trace, to find what
a proof would have to rule out before anyone tries to write one. Finding nothing proves
nothing. -/

namespace Bank.Fuzz

open Sprout Sprout.Diff

/-- A random number below `n` and the generator's next state. -/
def pick (seed n : Nat) : Nat × Nat := let s := lcg seed; (bits s % max n 1, s)

/-- A random amount: usually small, sometimes near the limits of what the app believes. -/
def amount (seed : Nat) : Int × Nat :=
  let (k, s) := pick seed 10
  let (m, s) := pick s 3000
  let v : Int := match k with
    | 0 => 9999999 - m | 1 => -(9999999 - m) | 2 => 0
    | 3 | 4 | 5 => m | _ => -(m : Int) / 10
  (v, s)

/-- A random reply the contract allows to `q`. -/
def reply (q : BankRequest) (seed : Nat) : BankReply × Nat := Id.run do
  let (ok, s) := pick seed 6
  if ok == 0 || q.kind == .Transfer then
    return ({ ok := ok != 0, version := 0, today := 0, opening := 0, txns := [] }, s)
  let (edge, s) := pick s 25
  let (day, s) := pick s 70
  -- Now and then a day at the very end of what an Int holds.
  let today : Int := if edge == 0 then 2147483647 - (day % 3 : Nat) else day
  let (version, s) := pick s 5
  let (opening, s) := amount s
  let (n, s) := pick s 6
  let mut txns := []
  let mut s := s
  for _ in [0:n] do
    let (back, s1) := pick s 34
    let (a, s2) := amount s1
    txns := txns ++ [({ day := today - back + 2, amount := a } : Txn)]
    s := s2
  return ({ ok := true, version := q.since + version, today, opening, txns }, s)

/-- One run of `n` steps from `seed`: each promise it breaks, the first time, with the
steps to there and what the screen showed. -/
def run (promises : List Promise) (seed n : Nat) : List (String × List String × List String) :=
  Id.run do
  let .ok (w0, s0) := model.start | return [("never_crashes", ["launch"], [])]
  let mut found : List (String × List String × List String) := []
  let mut w := w0
  let mut tr : Trace := [s0]
  let mut seed := seed
  let mut path : List String := []
  for _ in [0:n] do
    let screen := (model.view w.st).toOption.getD []
    let centres := Check.buttonCentres (model.screen screen)
    let (t, s) := pick seed 2
    seed := s
    let step ← if w.pending.isEmpty || (t == 0 && !centres.isEmpty) then
        let (i, s) := pick seed centres.length
        seed := s
        let pos := centres[i]!
        path := path ++ [s!"{pos.1},{pos.2}"]
        pure (model.tap w pos)
      else
        let (k, s) := pick seed w.pending.length
        let (r, s) := reply (w.pending[k]!).2 s
        seed := s
        path := path ++ [s!"reply @{k} #{(w.pending[k]!).1}: {(BankReply.toValue r).show}"]
        pure (model.answer w k r)
    match step with
    | .error e => return found ++ [(s!"never_crashes", path, [e])]
    | .ok (w', st) =>
      w := w'
      tr := tr ++ [st]
      for p in promises do
        unless found.any (·.1 == p.name) || p.holds tr do
          found := found ++ [(p.name, path, tr.now.labels.filter (· != ""))]
  return found

end Bank.Fuzz
