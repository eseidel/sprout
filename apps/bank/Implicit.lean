import apps.bank.Observe

/-! # Bank: the implicit spec

Promises the agents made: rules their design relies on, and their reading of what the user
wants. Checked like the explicit ones, and committed, but nobody has asked for them. The
user can adopt one (it moves to `Promises.lean`) or argue against it (it goes). An agent
may revise or drop one, saying so, when the user asks for something it conflicts with. -/

namespace Promises.Bank
open Sprout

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

def implicit : List Promise := [
  confirmationMatchesMove, moveWithinBalance, movesNeedBalances, balancesNotNegative,
  listedDaysAreRecent, totalAddsUp, everyTransactionCounts, failureIsOneScreen,
  failedHasNoBalance, inDayOrder]

end Promises.Bank
