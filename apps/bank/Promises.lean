import Sprout.Trace

/-! # Bank: its promises

Each is about what anyone could observe: what the bank told the app, what the app asked
the bank to do, and what it showed. See `Sprout.Trace`.
-/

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

/-! ## The promises -/

def confirmationMatchesMove : Promise where
  text := "The confirmation names the amount and the accounts the money really moved between."
  name := "confirmation_matches_move"
  holds tr :=
    let now := tr.now
    match now.labels.find? (·.startsWith "MOVED ") with
    | none => true
    | some label =>
      match (transfers tr).getLast? with
      | none => false
      | some q =>
        dollarsOf? (label.drop 6).toString == some q.amount
        && ((tr.replyTo q).map (fun r => (r.get "ok").toBool)).getD false
        && now.labels.all fun l =>
          (!l.startsWith "FROM " || l == "FROM " ++ name (q.body.get "account"))
          && (!l.startsWith "TO " || l == "TO " ++ name (q.body.get "to"))

def moveWithinBalance : Promise where
  text := "A move never exceeds what the account holds."
  name := "move_within_balance"
  holds tr :=
    let past := tr.before
    tr.now.sent.all fun q =>
      !(q.server == "bank" && q.kind "Transfer") ||
        let a := q.body.get "account"
        let out := ((unanswered past).filter (·.about a)).map (·.amount) |>.sum
        0 < q.amount && !(q.body.get "to").same a
          && match known past a with
            | some k => q.amount ≤ k - out
            | none => false

def movesNeedBalances : Promise where
  text := "Money only moves when both balances are known."
  name := "moves_need_balances"
  holds tr :=
    tr.now.sent.all fun q =>
      !(q.server == "bank" && q.kind "Transfer") || accounts.all fun a => (known tr.before a).isSome

def balancesNotNegative : Promise where
  text := "No balance on screen is ever negative."
  name := "balances_not_negative"
  holds tr := ["CHECKING", "SAVINGS", "TOTAL", "HIGHEST"].all fun l =>
    (tr.now.amountsAfter l).all (0 ≤ ·)

def listedDaysAreRecent : Promise where
  text := "Only transactions from the last 30 days are listed, and none from the future."
  name := "listed_days_are_recent"
  holds tr := (rowDays tr.now).all fun d => 0 ≤ d && d ≤ 29

def totalAddsUp : Promise where
  text := "The total is the two accounts' balances added up."
  name := "total_adds_up"
  holds tr :=
    let s := tr.now
    match s.amountAfter "TOTAL", s.amountAfter "CHECKING", s.amountAfter "SAVINGS" with
    | some t, some c, some v => t == c + v
    | _, _, _ => true

def everyTransactionCounts : Promise where
  text := "Every transaction the bank sends counts, even ones that look the same."
  name := "every_transaction_counts"
  holds tr := accounts.all fun a =>
    match known tr a with
    | some k => (tr.now.amountsAfter (name a)).all (· == k)
    | none => true

def failureIsOneScreen : Promise where
  text := "If an account fails to load, home only says so, offers to try again, and says how the last move went."
  name := "failure_is_one_screen"
  holds tr :=
    let s := tr.now
    let onlyFailure := s.labels.all fun l =>
      l == "" || l == "MY BANK" || l == "FAILED TO LOAD ACCOUNT" || l == "TRY AGAIN"
        || l.startsWith "MOVED " || l.startsWith "MOVING " || l == "MOVE FAILED"
    (!s.shows "FAILED TO LOAD ACCOUNT" || (onlyFailure && s.shows "TRY AGAIN"))
      && (!(accounts.any (failedNow tr)) || s.shows "MOVE MONEY" || s.shows "FAILED TO LOAD ACCOUNT")

def failedHasNoBalance : Promise where
  text := "An account that failed to load never shows a balance."
  name := "failed_has_no_balance"
  holds tr := accounts.all fun a =>
    !failedNow tr a || ((tr.now.amountsAfter (name a)).isEmpty && !tr.now.shows "TOTAL")

def inDayOrder : Promise where
  text := "Transactions are always listed newest first."
  name := "in_day_order"
  holds tr :=
    let ds := rowDays tr.now
    (ds.zip ds.tail).all fun (a, b) => a ≤ b

/-- Every button's left, bottom, width, height and fill, in screen coordinates. -/
partial def buttonBoxes (items : List Value) (ox oy : Int := 0) :
    List (Int × Int × Int × Int × Color) :=
  items.flatMap fun v => match v with
    | .button x y w h _ fill _ _ => [(ox + x, oy + y, w, h, fill)]
    | .group x y _ _ kids => buttonBoxes kids (ox + x) (oy + y)
    | _ => []

def buttonsAreRounded : Promise where
  text := "Every button has rounded corners."
  name := "buttons_are_rounded"
  asked := "I really wish that the buttons had rounded corners."
  holds tr :=
    let screen := tr.now.screen
    (buttonBoxes screen).all fun (x, y, w, h, fill) =>
      [(x, y), (x + w - 1, y), (x, y + h - 1), (x + w - 1, y + h - 1)].all fun corner =>
        pixel screen corner != fill

def all : List Promise := [
  confirmationMatchesMove, moveWithinBalance, movesNeedBalances, balancesNotNegative,
  listedDaysAreRecent, totalAddsUp, everyTransactionCounts, failureIsOneScreen,
  failedHasNoBalance, inDayOrder, buttonsAreRounded]

end Promises.Bank
