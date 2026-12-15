module

public import Sprout.App

/-!
# Promises: what the app does, over everything that has happened

A promise is a statement about the app's behavior as seen from outside it: a predicate on
the whole trace of what happened — launch, every tap (and the button it hit), every
request the app sent, every reply a server sent back, and every screen the app drew.
It never mentions the app's state or helper functions: those are how the app works, not
what it promises, and a promise written in their terms only restates the code.

Promises are written in Lean, not in Sprout, so they have the whole logic: quantifiers,
history ("before", "since", "at most once"), arithmetic. Each app's promises live in
`apps/<app>/Promises.lean`, listed in `apps/Promises.lean`.

Promises are a ratchet: intent only accumulates. Once a request becomes a promise, every
later change is checked against it ("all buttons are rounded" covers buttons added
later), and no change may weaken or remove one without the user asking for exactly that.

The app keeps a promise when it holds of every trace the app can produce. Every prefix of
such a trace is one too, so a promise usually says something about the latest step given
everything before it.

Promises written with `Bool` are checkable: the checker evaluates them on the traces it
explores, which refutes a broken one in seconds. A proof covers every trace.
-/

@[expose] public section

namespace Sprout

/-- A request the app sent: the server, the request, and its number in the order sent
(so two identical requests are still two). -/
structure Request where
  server : String
  body : Value
  id : Nat
  deriving Inhabited

/-- One thing that happened. -/
inductive Did where
  | launch
  /-- A tap at `pos`, and the label of the button it hit (`""` for none or an unlabelled
  one). -/
  | tap (pos : Pos) (label : String)
  /-- The server answered `req` with `reply`. -/
  | reply (req : Request) (reply : Value)
  /-- Time passed at the servers. -/
  | tick
  deriving Inhabited

structure Step where
  did : Did
  /-- Requests the app sent during this step. -/
  sent : List Request := []
  /-- What the app drew after it. -/
  screen : List Value := []
  deriving Inhabited

/-- Everything that has happened, oldest first. -/
abbrev Trace := List Step

structure Promise where
  /-- What was asked for, in English. -/
  text : String
  /-- Its name: a proof of it is the theorem `promise_<name>`. -/
  name : String
  /-- The user's words that it came from, verbatim. -/
  asked : String := ""
  holds : Trace → Bool

/-! ## Values -/

def Value.get (v : Value) (f : String) : Value :=
  match v with
  | .record _ fs => (fs.lookup f).getD .unit
  | _ => .unit

def Value.toInt : Value → Int
  | .int n => n
  | _ => 0

def Value.toBool : Value → Bool
  | .bool b => b
  | _ => false

def Value.toList : Value → List Value
  | .list vs => vs
  | _ => []

/-- Is `v` the enum case `e.c`? -/
def Value.is (v : Value) (e c : String) : Bool :=
  match v with
  | .tag e' c' => e == e' && c == c'
  | _ => false

def Value.same (a b : Value) : Bool := a.show == b.show

/-! ## Screens -/

/-- Every text and button label on a screen, in drawing order. -/
def labelsOf : List Value → List String
  | [] => []
  | .text _ _ s _ :: rest => s :: labelsOf rest
  | .button _ _ _ _ l _ _ _ :: rest => l :: labelsOf rest
  | .group _ _ _ _ kids :: rest => labelsOf kids ++ labelsOf rest
  | _ :: rest => labelsOf rest

/-- The label of the topmost button under `pos`, if any. -/
def labelAt (items : List Value) (pos : Pos) : Option String :=
  let rec relabel : Value → Value
    | .button x y w h l f i _ => .button x y w h l f i (.str l)
    | .group x y w h kids => .group x y w h (kids.map relabel)
    | v => v
  match listHit (items.map relabel) pos with
  | some (.str l) => some l
  | _ => none

def Step.labels (s : Step) : List String := labelsOf s.screen

def Step.shows (s : Step) (label : String) : Bool := s.labels.contains label

/-- The label drawn right after `label`: what a heading or name is showing. -/
def Step.after (s : Step) (label : String) : Option String :=
  let rec go : List String → Option String
    | a :: b :: rest => if a == label then some b else go (b :: rest)
    | _ => none
  go s.labels

def Step.tapped (s : Step) : Option String :=
  match s.did with
  | .tap _ l => some l
  | _ => none

/-- A dollar amount as the app shows it: `$1,234`, `-$25`, `+$600`. -/
def dollarsOf? (s : String) : Option Int :=
  let cs := s.toList
  let (neg, cs) := match cs with
    | '-' :: rest => (true, rest)
    | '+' :: rest => (false, rest)
    | _ => (false, cs)
  match cs with
  | '$' :: digits =>
    let ds := digits.filter (· != ',')
    if ds.isEmpty || !ds.all Char.isDigit then none
    else
      let n : Int := (String.ofList ds).toNat!
      some (if neg then -n else n)
  | _ => none

/-- Every text and button label, with where it is drawn on screen: left edge, baseline
and width (the font is 4 pixels a character). -/
def placed (items : List Value) (ox oy : Int := 0) : List (String × Int × Int × Int) :=
  match items with
  | [] => []
  | .text x y s _ :: rest => [(s, ox + x, oy + y, (4 * s.length - 1 : Int))] ++ placed rest ox oy
  | .button x y w h l _ _ _ :: rest =>
    let tw : Int := 4 * l.length - 1
    [(l, ox + x + (w - tw) / 2, oy + y + (h - 5) / 2, tw)] ++ placed rest ox oy
  | .group x y _ _ kids :: rest => (placed kids (ox + x) (oy + y)) ++ placed rest ox oy
  | _ :: rest => placed rest ox oy

/-- The amounts that belong to `label`, read the way a person would: drawn on the same
line to its right, or just below it in the same column. (A semantics tree would say
this outright; the toy has none.) -/
def Step.amountsAfter (s : Step) (label : String) : List Int :=
  let ps := placed s.screen
  ps.filterMap fun (l, x, y, w) =>
    if l != label then none
    else
      let beside := ps.filter fun (m, mx, my, _) => my == y && mx > x && (dollarsOf? m).isSome
      let below := ps.filter fun (m, mx, my, mw) =>
        y - 12 ≤ my && my < y && mx < x + w && x < mx + mw && (dollarsOf? m).isSome
      match beside ++ below with
      | (m, _) :: _ => dollarsOf? m
      | [] => none

/-- The first amount that belongs to `label`. -/
def Step.amountAfter (s : Step) (label : String) : Option Int :=
  (s.amountsAfter label).head?

/-! ## Traces -/

def Trace.now (tr : Trace) : Step := tr.getLast?.getD default

/-- Everything before the latest step. -/
def Trace.before (tr : Trace) : Trace := tr.dropLast

/-- Requests sent to `server`, oldest first. -/
def Trace.sentTo (tr : Trace) (server : String) : List Request :=
  tr.flatMap fun s => s.sent.filter (·.server == server)

/-- Replies from `server`, oldest first, each with its request. -/
def Trace.repliesFrom (tr : Trace) (server : String) : List (Request × Value) :=
  tr.filterMap fun s => match s.did with
    | .reply req r => if req.server == server then some (req, r) else none
    | _ => none

/-- The reply to `req`, if it has come. -/
def Trace.replyTo (tr : Trace) (req : Request) : Option Value :=
  (tr.findSome? fun s => match s.did with
    | .reply q r => if q.id == req.id then some r else none
    | _ => none)

/-- The steps after the last one satisfying `p` (all of them if none does). -/
def Trace.since (tr : Trace) (p : Step → Bool) : Trace :=
  (tr.reverse.takeWhile (!p ·)).reverse

end Sprout
