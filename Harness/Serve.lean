import Sprout
import apps.Promises
import apps.Models
import apps.bank.Fuzz

/-!
# Harness: the app server

Runs an app for the Mac harness (`Harness/Mac`), over stdin and stdout, one line each
way. Outside anything proved.

    serve APP_DIR                load every .sprout file in APP_DIR and run it
    serve --check APP_DIR [--limit N]  check the app's promises (apps/<app>/Promises.lean) on the trace to every reachable state
    serve --screens APP_DIR [--limit N]  every distinct screen, to out/screens.json
    serve --replay APP_DIR STEP...  follow the steps (`x,y`, `r:k:i`) and evaluate each promise
    serve --emit APP_DIR NS      print the app as a clean Lean model in namespace NS
    serve --diff APP_DIR [RUNS] [STEPS]  run the translation and the interpreter side by side

Requests: `reset`, `tap X Y` (a pixel, `y` up), `tick` (time passes at the stand-in
servers), `reply K I` (answer pending request K
with its contract's reply I), `fake on|off` (whether stand-in servers answer requests
at once; on by default), `frame`, `state`, `items` (the text and buttons on screen, as
JSON). Frames are answered
with `frame W H PIXELS` (one color digit 0–7 per pixel, top row first), `state` with
`state VALUE`, and failures with `error MESSAGE`. A tap that fails leaves the state as it
was.
-/

open Sprout System

def loadDir (dir : FilePath) (prog : Program) : IO (Except String Program) := do
  let mut files := #[]
  for e in ← dir.readDir do
    if e.path.extension == some "sprout" then files := files.push e.path
  if files.isEmpty then return .error s!"no .sprout files in {dir}"
  let mut prog := prog
  for f in files.qsort (·.toString < ·.toString) do
    match Parse.parse (← IO.FS.readFile f) with
    | .ok p => prog := prog.append p
    | .error e => return .error s!"{f.fileName.getD f.toString}:{e}"
  return .ok prog

/-- The app in `dir`, plus `servers/<name>/` for each server it uses. -/
def loadApp (dir : FilePath) : IO (Except String Program) := do
  match ← loadDir dir {} with
  | .error e => return .error e
  | .ok app =>
    let mut prog := app
    for s in app.uses do
      let sdir := dir / ".." / ".." / "servers" / s
      unless ← sdir.isDir do return .error s!"uses {s}, but there is no servers/{s}"
      match ← loadDir sdir {} with
      | .ok sp => prog := prog.append { sp with uses := [] }
      | .error e => return .error s!"servers/{s}/{e}"
    return .ok prog

def render (p : Program) (st : Value) : String :=
  match view p st with
  | .error e => s!"error {e}"
  | .ok items => Id.run do
    let scr := p.screenOf
    let mut out := s!"frame {scr.width} {scr.height} "
    for row in [0:scr.height] do
      for x in [0:scr.width] do
        let y : Int := (scr.height - 1 - row : Nat)
        out := out.push (Char.ofNat (48 + (pixel items (x, y)).index))
    return out

/-- The display list's text and buttons, in screen coordinates, as JSON. -/
partial def itemsJson (items : List Value) (dx dy : Int) : List String :=
  items.flatMap fun v => match v with
    | .text x y s _ => [s!"\{\"kind\":\"text\",\"text\":\"{s}\",\"x\":{x + dx},\"y\":{y + dy}}"]
    | .button x y w h l _ _ _ =>
      [s!"\{\"kind\":\"button\",\"text\":\"{l}\",\"x\":{x + dx},\"y\":{y + dy},\"w\":{w},\"h\":{h}}"]
    | .group x y _ _ vs => itemsJson vs (x + dx) (y + dy)
    | _ => []

def oneLine (s : String) : String := s.replace "\n" " "

/-- With `fake` on, the stand-in servers answer each request as soon as it's sent. -/
partial def loop (p : Program) (w : Option World) (fake : Bool) : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let line ← stdin.getLine
  if line.isEmpty then return
  let say (s : String) : IO Unit := do stdout.putStrLn (oneLine s); stdout.flush
  let settle (w : World) : Except String World := if fake then serveAll p w else pure w
  let step (r : Except String World) (what : String) : IO Unit := do
    match r >>= settle with
    | .ok w' => say (render p w'.st); loop p (some w') fake
    | .error e => say s!"error {what}: {e}"; loop p w fake
  match line.trimAscii.toString.splitOn " " with
  | ["reset"] =>
    match (launchW p >>= startServers p) >>= settle with
    | .ok w => say (render p w.st); loop p (some w) fake
    | .error e => say s!"error init: {e}"; loop p none fake
  | ["tick"] =>
    match w with
    | some cur => step (tickW p cur) "tick"
    | none => say "error not running"; loop p w fake
  | ["fake", "on"] => say "ok"; loop p w true
  | ["fake", "off"] => say "ok"; loop p w false
  | ["frame"] =>
    say (w.map (render p ·.st) |>.getD "error not running"); loop p w fake
  | ["items"] =>
    match w with
    | some w => match view p w.st with
      | .ok items => say ("items [" ++ ",".intercalate (itemsJson items 0 0) ++ "]")
      | .error e => say s!"error {e}"
    | none => say "error not running"
    loop p w fake
  | ["state"] =>
    say (w.map (s!"state {·.show}") |>.getD "error not running"); loop p w fake
  | ["tap", x, y] =>
    match w, x.toInt?, y.toInt? with
    | some cur, some x, some y => step (tapW p cur (x, y)) s!"tap {x}, {y}"
    | none, _, _ => say "error not running"; loop p w fake
    | _, _, _ => say "error bad tap"; loop p w fake
  | ["reply", k, i] =>
    match w, k.toNat?, i.toNat? with
    | some cur, some k, some i =>
      step (do
        let rs ← allowedReplies p cur k
        let some r := rs[i]? | throw s!"the contract has no reply {i}"
        deliver p cur k r) s!"reply {k} {i}"
    | none, _, _ => say "error not running"; loop p w fake
    | _, _, _ => say "error bad reply"; loop p w fake
  | _ => say s!"error unknown request: {line.trimAscii}"; loop p w fake

partial def failLoop (msg : String) : IO Unit := do
  let line ← (← IO.getStdin).getLine
  if line.isEmpty then return
  let stdout ← IO.getStdout
  stdout.putStrLn (oneLine s!"error {msg}"); stdout.flush
  failLoop msg

def main (args : List String) : IO UInt32 := do
  match args with
  | "--check" :: dir :: rest =>
    let limit := match rest with
      | ["--limit", n] => n.toNat?.getD 100000
      | _ => 100000
    let t0 ← IO.monoMsNow
    match ← loadApp dir with
    | .ok p =>
      let app := (System.FilePath.mk dir).fileName.getD dir
      let r := Check.check p (Promises.forApp app) limit
      let ms := (← IO.monoMsNow) - t0
      IO.FS.createDirAll "out"
      let h ← IO.FS.Handle.mk "out/timing.log" .append
      h.putStrLn s!"check {dir} {r.states} states {ms} ms"
      let scope := if r.complete then s!"all {r.states} reachable states" else s!"{r.states} states, not all"
      IO.println s!"explored {scope}"
      let mut json : Array String := #[]
      for (text, name, o) in r.results do
        match o with
        | .broken evs why =>
          let ts := " ".intercalate (evs.map (·.show))
          IO.println s!"✗ {text}\n    broken after {evs.length} steps: {(why.take 200).toString}\n    replay: {ts}"
          json := json.push s!"\{\"text\":{text.quote},\"fn\":{name.quote},\"status\":\"broken\",\"taps\":{ts.quote},\"why\":{(why.take 300).toString.quote}}"
        | .holds =>
          -- Server replies are drawn from the contract's examples, so exploring them all
          -- proves nothing about every reply.
          let all := r.complete && p.uses.isEmpty
          let status := if all then "proved" else "holds"
          IO.println s!"{if all then "✓" else "◐"} {text}"
          json := json.push s!"\{\"text\":{text.quote},\"fn\":{name.quote},\"status\":\"{status}\",\"states\":{r.states}}"
      IO.FS.createDirAll "out"
      IO.FS.writeFile "out/promises.json" ("[" ++ ",".intercalate json.toList ++ "]\n")
      return 0
    | .error e => IO.eprintln e; return 1
  | "--screens" :: dir :: rest =>
    let limit := match rest with
      | ["--limit", n] => n.toNat?.getD 20000
      | _ => 20000
    match ← loadApp dir with
    | .ok p =>
      match Check.screens p limit with
      | .ok ss =>
        let rows := ss.map fun (w, evs) =>
          let steps := " ".intercalate (evs.map (·.show))
          let texts := match view p w.st with
            | .ok items => (itemsJson items 0 0).take 6
            | .error _ => []
          s!"\{\"steps\":{steps.quote},\"frame\":{(render p w.st).quote},\"items\":[{",".intercalate texts}]}"
        IO.FS.createDirAll "out"
        IO.FS.writeFile "out/screens.json" ("[" ++ ",\n".intercalate rows ++ "]\n")
        IO.println s!"{ss.length} distinct screens"
        return 0
      | .error e => IO.eprintln e; return 1
    | .error e => IO.eprintln e; return 1
  | "--replay" :: dir :: steps =>
    match ← loadApp dir with
    | .error e => IO.eprintln e; return 1
    | .ok p =>
      let some evs := steps.mapM Check.Event.parse | IO.eprintln "bad step"; return 2
      match Check.replay p evs with
      | .error e => IO.println s!"crash: {e}"; return 1
      | .ok tr =>
        let app := (System.FilePath.mk dir).fileName.getD ""
        for q in Promises.forApp app do
          IO.println s!"{if q.holds tr then "✓" else "✗"} {q.name}"
        IO.println s!"after {tr.now.did.show}, the screen shows {tr.now.labels.filter (· != "")}"
        return 0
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
  | ["--emit", dir, ns] =>
    match ← loadApp dir with
    | .ok p => match Emit.program p ns with
      | .ok src => IO.print src; return 0
      | .error e => IO.eprintln e; return 1
    | .error e => IO.eprintln e; return 1
  | [dir] =>
    match ← loadApp dir with
    | .ok p => loop p none true
    | .error e => failLoop e
    return 0
  | _ => IO.eprintln "usage: serve APP_DIR"; return 2
