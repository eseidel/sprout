import Sprout

/-!
# Harness: the app server

Runs an app for the Mac harness (`Harness/Mac`), over stdin and stdout, one line each
way. Outside anything proved.

    serve APP_DIR                load every .sprout file in APP_DIR and run it
    serve --check APP_DIR        check the app's promises against every reachable state
    serve --emit APP_DIR NS      print the app as a clean Lean model in namespace NS

Requests: `reset`, `tap X Y` (a pixel, `y` up), `frame`, `state`, `items` (the
text and buttons on screen, as JSON). Frames are answered
with `frame W H PIXELS` (one color digit 0–7 per pixel, top row first), `state` with
`state VALUE`, and failures with `error MESSAGE`. A tap that fails leaves the state as it
was.
-/

open Sprout System

def loadApp (dir : FilePath) : IO (Except String Program) := do
  let mut files := #[]
  for e in ← dir.readDir do
    if e.path.extension == some "sprout" then files := files.push e.path
  if files.isEmpty then return .error s!"no .sprout files in {dir}"
  let mut prog : Program := {}
  for f in files.qsort (·.toString < ·.toString) do
    match Parse.parse (← IO.FS.readFile f) with
    | .ok p => prog := prog.append p
    | .error e => return .error s!"{f.fileName.getD f.toString}:{e}"
  return .ok prog

def render (p : Program) (st : Value) : String :=
  match view p st with
  | .error e => s!"error {e}"
  | .ok items => Id.run do
    let mut out := s!"frame {phone.width} {phone.height} "
    for row in [0:phone.height] do
      for x in [0:phone.width] do
        let y : Int := (phone.height - 1 - row : Nat)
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

partial def loop (p : Program) (st : Option Value) : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let line ← stdin.getLine
  if line.isEmpty then return
  let say (s : String) : IO Unit := do stdout.putStrLn (oneLine s); stdout.flush
  match line.trimAscii.toString.splitOn " " with
  | ["reset"] =>
    match launch p with
    | .ok st => say (render p st); loop p (some st)
    | .error e => say s!"error init: {e}"; loop p none
  | ["frame"] =>
    match st with
    | some st => say (render p st)
    | none => say "error not running"
    loop p st
  | ["items"] =>
    match st with
    | some s => match view p s with
      | .ok items => say ("items [" ++ ",".intercalate (itemsJson items 0 0) ++ "]")
      | .error e => say s!"error {e}"
    | none => say "error not running"
    loop p st
  | ["state"] =>
    say (st.map (s!"state {·.show}") |>.getD "error not running"); loop p st
  | ["tap", x, y] =>
    match st, x.toInt?, y.toInt? with
    | some s, some x, some y =>
      match tap p s (x, y) with
      | .ok s' => say (render p s'); loop p (some s')
      | .error e => say s!"error tap {x}, {y}: {e}"; loop p st
    | none, _, _ => say "error not running"; loop p st
    | _, _, _ => say "error bad tap"; loop p st
  | _ => say s!"error unknown request: {line.trimAscii}"; loop p st

partial def failLoop (msg : String) : IO Unit := do
  let line ← (← IO.getStdin).getLine
  if line.isEmpty then return
  let stdout ← IO.getStdout
  stdout.putStrLn (oneLine s!"error {msg}"); stdout.flush
  failLoop msg

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--check", dir] =>
    match ← loadApp dir with
    | .ok p =>
      let r := Check.check p
      let scope := if r.complete then s!"all {r.states} reachable states" else s!"{r.states} states, not all"
      IO.println s!"explored {scope}"
      let mut json : Array String := #[]
      for (text, name, o) in r.results do
        match o with
        | .broken taps why =>
          let ts := " ".intercalate (taps.map fun (x, y) => s!"{x},{y}")
          IO.println s!"✗ {text}\n    broken after {taps.length} taps: {(why.take 160).toString}\n    replay: --taps \"{ts}\""
          json := json.push s!"\{\"text\":{text.quote},\"fn\":{name.quote},\"status\":\"broken\",\"taps\":{ts.quote},\"why\":{(why.take 300).toString.quote}}"
        | .holds =>
          let status := if r.complete then "proved" else "holds"
          IO.println s!"{if r.complete then "✓" else "◐"} {text}"
          json := json.push s!"\{\"text\":{text.quote},\"fn\":{name.quote},\"status\":\"{status}\",\"states\":{r.states}}"
      IO.FS.createDirAll "out"
      IO.FS.writeFile "out/promises.json" ("[" ++ ",".intercalate json.toList ++ "]\n")
      return 0
    | .error e => IO.eprintln e; return 1
  | ["--emit", dir, ns] =>
    match ← loadApp dir with
    | .ok p => match Emit.program p ns with
      | .ok src => IO.print src; return 0
      | .error e => IO.eprintln e; return 1
    | .error e => IO.eprintln e; return 1
  | [dir] =>
    match ← loadApp dir with
    | .ok p => loop p none
    | .error e => failLoop e
    return 0
  | _ => IO.eprintln "usage: serve APP_DIR"; return 2
