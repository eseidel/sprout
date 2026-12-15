# Bake-off

Blind agents make the same changes to Bank in each style (`apps/bank-messages`,
`apps/bank-handlers`), then hidden checks score the result.

- `drive.py`: drives an app through `serve`: tap buttons by label, read the screen's text.
- `try.py`: what an agent gets to try its app; it logs every run to `try.log`.
- `accept.py APP_DIR`: the hidden acceptance checks for the first round's three tasks
  (no overdraft, choose the amount with - and +, LAST and UNDO).
