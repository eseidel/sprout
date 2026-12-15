# The language

Rust-like syntax, with value semantics (like Swift structs) and Swift's `inout`. If
you're unsure how to write something, write it as you would in Rust; the differences are
listed here.

```rust
enum Page { Home, Confirm }
struct State { balance: Int, page: Page }

fn init() -> State {
  return State { balance: 1234, page: Page.Home };
}

fn on_ok(inout st: State) {
  st.balance = st.balance - 25;
  st.page = Page.Home;
}

fn view(st: State) -> List<Draw> {
  if st.page == Page.Home {
    return [text(10, 54, "$" ++ str(st.balance), Color.Black)];
  }
  return [];
}
```

## Differences from Rust

- **Values are never shared.** `let b = a;` copies. There are no references, borrows or
  lifetimes. A function can change its own locals and its `inout` parameters, nothing
  else. There are no globals.
- **`inout`:** declare `fn f(inout x: T)`; call as a statement, `f(&x);` or
  `f(&st.field);`. The callee works on a copy that is written back when it returns. The
  same variable can't be passed `inout` twice in one call. Calls inside expressions
  can't pass `inout`.
- **Enum cases are written `Enum.Case`** (`Page.Home`), not `Page::Home`. Enums have no
  payloads. Compare with `==`. There is no `match`; use `if` / `else if`.
- **Every function that returns a value uses `return`.** No implicit last-expression
  return. A function with no return type may use a bare `return;`.
- **`let` is always mutable** (no `mut`): `let items = [a]; items = items ++ [b];`. It
  can't redefine a name that is already defined; a `let` inside an `if` block ends with
  the block, so separate branches may each `let` the same name.
- **Struct literals list every field.**
- **Types:** `Int` (32-bit; overflow and division by zero are errors), `Bool`,
  `String`, `List<T>` (a list of `T`s: `List<Draw>`, `List<Entry>`), `Draw` (one drawing
  item), `Fn`, and your structs and enums. Types are checked when a function is called and when it returns.
- **Strings and lists** join with `++`. `str(n)` formats an `Int`; `len(x)` is a
  string's or list's length; `at(list, i)` is item `i` (from 0; out of range is an
  error). `min(a, b)`, `max(a, b)`, `abs(n)`.
- **`for x in list { .. }`** runs the block once per item. `x` can't already be defined.
- No `while`, closures, methods, traits, generics, `match` or `Option`. Recursion works.
- **A function has at most 24 statements,** counting the ones inside `if` and `for`. Split
  up a longer one.
- Comments are `//`.

## Modules

Every `.sprout` file in an app's directory is part of one program. A file that starts with
`module ledger;` is a module, whose insides the rest of the app can't use:

```rust
module ledger;

struct Ledger { opening: Int, entries: List<Entry> }   // others can hold one, not look inside
pub struct Entry { day: Int, amount: Int }             // its fields are public

pub fn balance(l: Ledger) -> Int { ... }               // others can call it
fn insert(es: List<Entry>, e: Entry) -> List<Entry> { ... }
```

Enums are always public. A module that uses another says `import ledger;`; files that aren't
modules can use them all. Modules can't call the app around them. Names are shared by the
whole program, so two files can't define the same one.

What a module promises its callers is in `apps/<app>/specs/<Module>.lean`, in Lean. Proofs
about the rest of the app know only that.

## Drawing

`(0, 0)` is the bottom-left of the screen; `y` goes up. The screen is 48 × 80 unless the
app declares another size, as `screen 96 160;`. A view returns a list of
items; later items draw over earlier ones; the background is white.

- `rect(x, y, w, h, color)`
- `text(x, y, s, color)`: 3×5 pixel capitals, 4 pixels per character
  (`4 * len(s) - 1` wide), bottom-left corner at `(x, y)`.
- `button(x, y, w, h, label, fill, ink, action)`: a filled rectangle with the label
  centred. `action` is what a tap on it does (see below).
- `group(x, y, w, h, items)`: `items` in the group's own coordinates, clipped to it.

Colors: `Color.Black`, `Blue`, `Green`, `Cyan`, `Red`, `Magenta`, `Yellow`, `White`.

## An app

- `fn init() -> State`: the state the app starts in.
- `fn view(st: State) -> List<Draw>`: what to show.
- What a button's `action` is, in one of two styles:
  - a function `fn on_x(inout st: State)`, called with the state when the button is
    tapped; or
  - any other value (usually an enum case), passed to
    `fn update(st: State, m: Msg) -> State`, which returns the new state.

A tap goes to the topmost button under it; a tap on no button does nothing.

## Servers

An app can do nothing outside itself without a capability. `uses bank;` gives it a
capability for the bank's server, `ctx.bank`, where `ctx: Ctx` is handed to `init` and
`update` (the messages style only):

```rust
uses bank;

fn init(inout ctx: Ctx) -> State {
  ask(&ctx.bank, BankRequest { kind: Kind.History, account: Account.Checking,
    to: Account.Checking, amount: 0 });
  return State { ... };
}

fn update(st: State, m: Msg, inout ctx: Ctx) -> State { ... }

// Each reply arrives later, with the request it answers.
fn on_bank(st: State, req: BankRequest, reply: BankReply, inout ctx: Ctx) -> State { ... }
```

`ask(&ctx.<server>, request);` sends a request; it is a statement. Replies can arrive in
any order, and any reply the server's contract allows can arrive. A server's requests,
replies and contract are in `servers/<name>/contract.sprout`: read it before using the
server.

## Promises

Promises aren't written in Sprout. A promise is a statement about what the app does, as
anyone outside it could observe: a predicate, in Lean, over the app's whole trace — every
tap and the button it hit, every request sent, every server reply, every screen drawn.
It never mentions the app's state or its functions: those are how the app works, and a
promise written in their terms only restates the code.

An app's spec has two levels. The explicit spec is what the user asked for:
`apps/<app>/Promises.lean` (promises, each with the user's words in `asked`) and
`apps/<app>/constraints.md` (what no promise can check). It is append-only; only the user
retires part of it. The implicit spec, `apps/<app>/Implicit.lean`, is what agents added:
checked like the rest, but nobody asked for it. Requests are logged, verbatim, in
`apps/<app>/intent.jsonl`. Each app is listed in `apps/Promises.lean`; `Sprout/Trace.lean`
has the trace and the helpers for reading it. For example:

    def balanceNeverNegative : Promise where
      text := "The balance never goes negative."
      name := "balance_never_negative"
      holds tr := (tr.now.amountsAfter "BALANCE").all (0 ≤ ·)

The app keeps a promise when it holds of every trace the app can produce. Every prefix of
a trace is one too, so a promise usually constrains the latest step (`tr.now`) given
everything before it (`tr.before`). After changing promises, run `bazel build //:serve`.
