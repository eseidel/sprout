# sprout

A toy: tiny tappable apps on a small pixel screen, small enough to prove things about.

Apps are written in `.sprout` files, a small Rust-like language (see
[docs/LANGUAGE.md](docs/LANGUAGE.md)). An app's view returns a display list; tapping a
button changes the app's state. Values are never shared, so a function can only change
what it was handed.

```sh
bazel build //:serve
swift run --package-path Harness/Mac Harness --app bank
```

The window shows the app's screen; a click is a tap on the pixel under it. Saving any
`.sprout` file reloads the app and replays your taps so far, so it comes back where you
left it. Errors (parse, runtime) show in the sidebar. ⌘Z undoes a tap, ⌘R reloads, ⇧⌘R
resets. The taps are written to `out/session.json`.

## Layout

- `Sprout/`: the language (syntax, parser, a reference interpreter), what a display list
  shows, and the app contract (`App.lean`).
- `apps/`: apps, one directory each, with the app's promises in `Promises.lean`.
- `servers/`: servers apps talk to: each has a contract and an unproved stand-in.
- `Harness/`: `Serve.lean` runs an app over stdin and stdout; `Mac/` is the window.

## Two styles

A button changes state in one of two ways:

- **messages:** a button carries a value (`Msg.Pay`), and
  `fn update(st: State, m: Msg) -> State` returns the new state. Bank uses this.
- **handlers:** a button carries a function, `fn on_pay(inout st: State)`, which changes
  the state it is handed and nothing else.

## Promises

An app's promises are what it should always or never do, in English and as Lean
predicates over everything observable that has happened: taps, requests, replies and
screens (`apps/<app>/Promises.lean`; see `Sprout/Trace.lean`). They never mention the app's
internal state.

- `serve --check APP_DIR` explores the app's reachable states breadth first, tapping every
  button and trying every reply each server's contract allows, and checks every promise
  on the trace to each state. It reports each as broken (with the shortest steps that
  break it) or holding in every state explored. It takes seconds.
- `tools/promise APP "ENGLISH"` has an agent (Claude Code) write an English promise into
  the app's promises file, then checks it.
- `tools/prove APP` checks the app's Lean proofs and marks each promise that is proved for
  every trace.

The window shows the promises. Type one in English to check it, press **Show me** to watch a
broken one break, and press **Prove** to run the proofs.

## Proofs

An app is translated into plain Lean functions (`Sprout/Emit.lean`). `Sprout/Model.lean` says
what the platform does with them: any tap, anywhere, and any reply the server's contract
allows, in any order. A proof covers every such run, unlike `--check`, which explores some.

- `apps/<app>/specs/<Module>.lean` says what each module's functions do. Proofs outside the
  module see only that: the build hides the code, so a module's insides can change without
  touching any proof but its own.
- `apps/<app>/proofs/` holds the proofs: one file per module, `App.lean` for promises
  proved from the modules' specs, and `Screens.lean` for promises about what is drawn.
- `apps/<app>/proved.txt` lists the promises proved, each with its proof file. Most of
  Bank's are not proved yet.
- The build writes the statement of every theorem from the specs and promises, and a proof
  file only fills it in. It refuses `sorry`, axioms and anything else that could make a
  statement mean something different (`tools/lean/gate.py`).
- `tools/refute APP` goes the other way: it finds runs that break promises, and has Lean
  confirm each one it can.

The proofs trust that the translation matches the interpreter (tested on random runs, not
proved) and that `Sprout/Model.lean` matches the platform. They say nothing about a compiled
binary.

## Running Lean

Only through Bazel, which downloads Lean and runs it under a memory cap
(`tools/lean/capped`): proof checks can otherwise use up the machine's memory. `lean` and
`lake` fail here on purpose. See [CLAUDE.md](CLAUDE.md).
