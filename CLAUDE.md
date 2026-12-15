# Working in this repo

## Lean runs only through Bazel

A single Lean proof check can take 30+ GB. Several at once have panicked the Mac this is
developed on. So every Lean process here runs as a Bazel target, under `tools/lean/capped`,
which kills it at its limit and keeps all of them together under one budget for the machine.

- Never run `lean`, `lake`, `leanc` or `elan`, or call a Lean binary by its path, and never
  raise a limit to get something through. There is no lakefile, and `lean-toolchain` names a
  toolchain that doesn't exist, so those commands fail here on purpose.
- Build: `bazel build //...`. Run an app or the checker: `bazel build //:serve`, then
  `bazel-bin/serve ...`.
- Proofs: `tools/prove bank`. Counterexamples: `tools/refute bank`.
- Try something out (`#eval`, a proof in progress): write `scratch/NAME.lean`, then
  `tools/try scratch/NAME.lean`.
- A new module goes in `MODULES` in `BUILD.bazel`, with what it imports.
- "capped: lean used more than 4 GB" means the proof is too expensive: split it into lemmas
  or avoid having the kernel evaluate so much. `gb` on a target can go up to 8 if it must.
- Don't change `BUDGET_GB` in `tools/lean/capped`.

`apps/bank/Model.lean` is generated (`//:bank_model`); read it in `bazel-bin/apps/bank/`.
