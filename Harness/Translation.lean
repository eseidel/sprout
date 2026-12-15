import Harness.Load
import apps.Models
import apps.Promises
import apps.bank.Fuzz

/-!
# Harness: running an app's Lean translation

    translation --diff APP_DIR [RUNS] [STEPS]  run the translation and the interpreter side by side
    translation --fuzz bank RUNS STEPS  random runs, keeping the shortest that breaks each promise
-/

open Sprout

def main (args : List String) : IO UInt32 := do
  match args with
  | "--diff" :: dir :: rest =>
    let runs := (rest.head? >>= String.toNat?).getD 1000
    let steps := (rest[1]? >>= String.toNat?).getD 60
    match ← loadApp dir with
    | .error e => IO.eprintln e; return 1
    | .ok p =>
      let app := (System.FilePath.mk dir).fileName.getD ""
      let some diff := Models.diff app | IO.eprintln s!"{app} has no translation"; return 1
      let mut bad := 0
      for i in [0:runs] do
        if let some why := diff p (i * 7919 + 1) steps then
          bad := bad + 1
          if bad ≤ 3 then IO.println s!"run {i}: {why}"
      IO.println s!"{runs} runs of {steps} steps: {bad} differed"
      return (if bad == 0 then 0 else 1)
  | ["--fuzz", "bank", runs, steps] =>
    let mut best : List (String × List String × List String) := []
    for i in [0:runs.toNat!] do
      for (n, path, why) in Bank.Fuzz.run Promises.Bank.all (i * 104729 + 7) steps.toNat! do
        match best.find? (·.1 == n) with
        | some (_, p, _) => if path.length < p.length then
            best := best.map fun b => if b.1 == n then (n, path, why) else b
        | none => best := best ++ [(n, path, why)]
    for (n, path, why) in best do
      IO.println s!"✗ {n} after {path.length} steps:"
      for st in path do IO.println s!"    {st}"
      IO.println s!"  screen: {why}"
    IO.println s!"{best.length} promises broken in {runs} runs of {steps} steps"
    return 0
  | _ => IO.eprintln "usage: translation --diff APP_DIR | --fuzz APP RUNS STEPS"; return 2
