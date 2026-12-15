import Sprout

/-! # Reading an app's source files -/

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
      | .ok sp => prog := prog.append { sp with
          uses := []
          modules := [(s, [])]
          structs := sp.structs.map ({ · with mod := s, isPub := true })
          enums := sp.enums.map ({ · with mod := s })
          fns := sp.fns.map ({ · with mod := s, isPub := true }) }
      | .error e => return .error s!"servers/{s}/{e}"
    for m in "" :: app.modules.map (·.1) do
      if let .error e := Emit.checkModule prog m then return .error e
    return .ok prog
