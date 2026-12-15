module

public import Sprout.Trace

/-! # Bank: reading what happened

What the bank said, what the app asked it, and what the app showed, for Bank's promises
to be written in. -/

@[expose] public section
namespace Promises.Bank
open Sprout

/-! ## What the bank said -/

def checking : Value := .tag "Account" "Checking"
def savings : Value := .tag "Account" "Savings"
def accounts : List Value := [checking, savings]

def name (a : Value) : String := if a.is "Account" "Checking" then "CHECKING" else "SAVINGS"

def _root_.Sprout.Request.kind (r : Request) (k : String) : Bool := (r.body.get "kind").is "Kind" k
def _root_.Sprout.Request.about (r : Request) (a : Value) : Bool := (r.body.get "account").same a
def _root_.Sprout.Request.amount (r : Request) : Int := (r.body.get "amount").toInt

/-- The balance a history reports: the opening balance plus every transaction, repeats
included. -/
def reported (reply : Value) : Int :=
  (reply.get "opening").toInt + ((reply.get "txns").toList.map (·.get "amount" |>.toInt)).sum

/-- What the bank has told the app `a` holds: its latest history, plus every transfer
it has since confirmed. Nothing if its latest history failed. (A failed watch leaves
the last history standing.) -/
def known (tr : Trace) (a : Value) : Option Int :=
  tr.foldl (init := none) fun k s => match s.did with
    | .reply q r =>
      if q.server != "bank" then k
      else if q.kind "History" && q.about a then
        if (r.get "ok").toBool then some (reported r) else none
      else if q.kind "Watch" && q.about a && (r.get "ok").toBool then some (reported r)
      else if q.kind "Transfer" && (r.get "ok").toBool then
        if q.about a then k.map (· - q.amount)
        else if (q.body.get "to").same a then k.map (· + q.amount)
        else k
      else k
    | _ => k

def transfers (tr : Trace) : List Request := (tr.sentTo "bank").filter (·.kind "Transfer")

/-- Transfers sent and not answered yet. -/
def unanswered (tr : Trace) : List Request :=
  (transfers tr).filter fun q => (tr.replyTo q).isNone

/-- The latest word on `a`'s history is a failed reply, and nothing has been asked about
it since. -/
def failedNow (tr : Trace) (a : Value) : Bool :=
  let isAboutA : Step → Bool := fun s =>
    s.sent.any (fun q => q.server == "bank" && (q.kind "History" || q.kind "Watch") && q.about a)
    || match s.did with
      | .reply q _ => q.server == "bank" && q.kind "History" && q.about a
      | _ => false
  match tr.reverse.find? isAboutA with
  | some s => match s.did with
    | .reply q r => q.kind "History" && !(r.get "ok").toBool
    | _ => false
  | none => false

def daysAgo? (label : String) : Option Int :=
  if label == "TODAY" then some 0
  else if label.endsWith "D AGO" then
    let n := (label.dropEnd 5).toString
    if !n.isEmpty && n.all Char.isDigit then some n.toNat! else some (-1)
  else none

/-- The transaction rows' days, top to bottom. -/
def rowDays (s : Step) : List Int :=
  (s.labels.dropWhile (!·.startsWith "LATEST")).filterMap daysAgo?

/-- Every button's left, bottom, width, height and fill, in screen coordinates. -/
def buttonBoxes (items : List Value) (ox oy : Int := 0) : List (Int × Int × Int × Int × Color) :=
  match items with
  | [] => []
  | .button x y w h _ fill _ _ :: rest => ([(ox + x, oy + y, w, h, fill)]) ++ buttonBoxes rest ox oy
  | .group x y _ _ kids :: rest => (buttonBoxes kids (ox + x) (oy + y)) ++ buttonBoxes rest ox oy
  | _ :: rest => buttonBoxes rest ox oy

end Promises.Bank
