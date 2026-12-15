# sprout

A toy: tiny tappable apps on a 48 × 80 pixel screen, small enough to prove things about.

Apps are written in `.sprout` files, a small Rust-like language (see
[docs/LANGUAGE.md](docs/LANGUAGE.md)). An app's view returns a display list; tapping a
button changes the app's state. Values are never shared, so a function can only change
what it was handed.

```sh
lake build serve
swift run --package-path Harness/Mac Harness --app bank-messages   # or bank-handlers
```

The window shows the app's screen; a click is a tap on the pixel under it. Saving any
`.sprout` file reloads the app and replays your taps so far, so it comes back where you
left it. Errors (parse, runtime) show in the sidebar. ⌘Z undoes a tap, ⌘R reloads, ⇧⌘R
resets. The taps are written to `out/session.json`.

## Layout

- `Sprout/`: the language (syntax, parser, a reference interpreter), what a display list
  shows, and the app contract (`App.lean`).
- `apps/`: apps, one directory each. `bank-messages` and `bank-handlers` are the same
  app written in the two styles below.
- `Harness/`: `Serve.lean` runs an app over stdin and stdout; `Mac/` is the window.

## Two styles

The same Bank app, two ways for a button to change state:

- **messages** (`apps/bank-messages`): a button carries a value (`Msg.Pay`), and
  `fn update(st: State, m: Msg) -> State` returns the new state.
- **handlers** (`apps/bank-handlers`): a button carries a function,
  `fn on_pay(inout st: State)`, which changes the state it is handed and nothing else.

## Promises

An app's `promises.sprout` lists what should always be true, in English and as code.

- `serve --check APP_DIR` explores the app's reachable states breadth first, tapping every
  button, and reports each promise as broken (with the shortest taps that break it) or
  holding in every state explored. It takes seconds.
- `tools/promise APP "ENGLISH"` has an agent (Claude Code) write an English promise into
  `promises.sprout`, then checks it.
- `tools/prove APP` is the slow step: it builds the app's Lean proofs and marks each
  promise with a theorem `promise_<fn>` as proved for every sequence of taps.

The window shows the promises. Type one in English to check it, press **Show me** to watch a
broken one break, and press **Prove** to run the proofs. `apps/bank-v1` is the first Bank,
which breaks its promise after 100 taps.

## Proofs

`serve --emit APP_DIR NS` translates an app into plain Lean functions (`Sprout/Emit.lean`).
`Proofs/Bank/Props.lean` proves that for every sequence of taps, Bank never crashes and
its balance never goes negative. `lake exe bank-diff` checks the translation against the
interpreter on random taps.

    .lake/build/bin/serve --emit apps/bank-messages Proofs.Bank > Proofs/Bank/Model.lean
    lake build Proofs && lake exe bank-diff
