import Proofs.Bank.Model
import Sprout

/-! Differential test: the clean model against the interpreter, on random tap sequences.
Both must fail or succeed together and show the same display list after every tap. -/

open Sprout Sprout.Clean Proofs.Bank

def msgValue (m : Msg) : Value :=
  .tag "Msg" ((toString (repr m)).splitOn ".").getLast!

def showItems (items : List (Item Msg)) : String := (Value.list (items.map (·.toValue msgValue))).show

def main (args : List String) : IO UInt32 := do
  let src ← IO.FS.readFile "apps/bank-messages/bank.sprout"
  let src2 ← IO.FS.readFile "apps/bank-messages/text.sprout"
  let .ok p := (do pure ((← Parse.parse src).append (← Parse.parse src2)) : Except String Program)
    | IO.eprintln "parse failed"; return 1
  let runs := (args.head? >>= String.toNat?).getD 200
  let mut gen := mkStdGen 42
  let mut failures := 0
  let mut taps := 0
  for _ in [0:runs] do
    let .ok v0 := launch p | IO.eprintln "init failed"; return 1
    let .ok c0 := «init» | IO.eprintln "model init failed"; return 1
    let mut v := v0
    let mut c := c0
    for _ in [0:60] do
      -- Mostly button centres, sometimes any pixel.
      let (r, g) := randNat gen 0 9; gen := g
      let pos ← if r < 8 then do
          match view p v with
          | .ok items =>
            let bs := items.filterMap fun i => match i with
              | .button x y w h .. => some (x + w / 2, y + h / 2)
              | _ => none
            let (k, g) := randNat gen 0 (bs.length - 1); gen := g
            pure (bs[k]?.getD (0, 0))
          | .error _ => pure (0, 0)
        else do
          let (x, g) := randNat gen 0 47; gen := g
          let (y, g) := randNat gen 0 79; gen := g
          pure ((x : Int), (y : Int))
      taps := taps + 1
      match tap p v pos, tapMsg «view» «update» c pos with
      | .ok v', .ok c' =>
        let a := (view p v').map (Value.list · |>.show)
        let b := («view» c').map showItems
        if a.toOption != b.toOption then
          failures := failures + 1
          IO.println s!"MISMATCH at {pos}:\n  interpreter {a.toOption}\n  model       {b.toOption}"
        v := v'; c := c'
      | .error _, .error _ => break
      | x, y =>
        failures := failures + 1
        IO.println s!"MISMATCH at {pos}: interpreter ok={x.toBool} model ok={y.toBool}"
        break
  IO.println s!"{runs} runs, {taps} taps, {failures} mismatches"
  return if failures == 0 then 0 else 1
