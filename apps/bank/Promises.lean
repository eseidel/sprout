module

public import apps.bank.Implicit

/-! # Bank: the explicit spec

What the user asked for, as promises, each with their words (`asked`). Append-only: only
the user retires one, by saying so, and a request that contradicts one stops and is
explained to them. `Implicit.lean` holds what the agents added. -/

@[expose] public section
namespace Promises.Bank
open Sprout

def buttonsAreRounded : Promise where
  text := "Every button has rounded corners."
  name := "buttons_are_rounded"
  asked := "I really wish that the buttons had rounded corners."
  holds tr :=
    let screen := tr.now.screen
    (buttonBoxes screen).all fun (x, y, w, h, fill) =>
      [(x, y), (x + w - 1, y), (x, y + h - 1), (x + w - 1, y + h - 1)].all fun corner =>
        pixel screen corner != fill

/-- Does `label` contain `word` (in capitals), in any case? -/
def mentions (label word : String) : Bool := (label.toUpper.splitOn word).length > 1

/-- Every labelled button's label, bottom and height, in screen coordinates. -/
def labelledButtons (items : List Value) (oy : Int := 0) : List (String × Int × Int) :=
  match items with
  | [] => []
  | .button _ y _ h l _ _ _ :: rest => (if l == "" then [] else [(l.toUpper, oy + y, h)]) ++ labelledButtons rest oy
  | .group _ y _ _ kids :: rest => (labelledButtons kids (oy + y)) ++ labelledButtons rest oy
  | _ :: rest => labelledButtons rest oy

/-- The buttons that set how much to move: `+1`, `+$100`, and `ALL`, `MAX` and `CLEAR`
beside them. None on a screen without a `+` button. -/
def amountButtons (s : Step) : List (String × Int × Int) :=
  let adds (l : String) : Bool :=
    let digits := l.toList.filter fun c => c != '+' && c != '$' && c != ','
    l.startsWith "+" && !digits.isEmpty && digits.all Char.isDigit
  let bs := labelledButtons s.screen
  if bs.any (adds ·.1) then
    bs.filter fun (l, _, _) => adds l || l == "ALL" || l == "MAX" || l == "CLEAR"
  else []

/-- The account a move being chosen takes money from, as the screen says it: the first
account named on a line of text naming both (`CHECKING → SAVINGS`), or the one on a line
starting `FROM`. Buttons' labels don't count. -/
def shownSource (s : Step) : Option String :=
  let buttons := (labelledButtons s.screen).map (·.1)
  let texts := (placed s.screen).filter fun (l, _, _, _) => l != "" && !buttons.contains l.toUpper
  let lines := texts.map fun (_, _, y, _) =>
    let onLine := (texts.filter fun (_, _, y', _) => y' == y).mergeSort fun a b => a.2.1 ≤ b.2.1
    (" ".intercalate (onLine.map (·.1))).toUpper
  lines.findSome? fun l =>
    let c := mentions l "CHECKING"
    let v := mentions l "SAVINGS"
    if c && v then
      some (if mentions ((l.splitOn "SAVINGS").headD "") "CHECKING" then "CHECKING" else "SAVINGS")
    else if l.startsWith "FROM" && c then some "CHECKING"
    else if l.startsWith "FROM" && v then some "SAVINGS"
    else none

/-- Every text on screen that isn't a button's label, in capitals: left, bottom, width. -/
def plainTexts (items : List Value) (ox oy : Int := 0) : List (String × Int × Int × Int) :=
  match items with
  | [] => []
  | .text x y l _ :: rest => (if l == "" then [] else [(l.toUpper, ox + x, oy + y, (4 * l.length - 1 : Int))]) ++ plainTexts rest ox oy
  | .group x y _ _ kids :: rest => (plainTexts kids (ox + x) (oy + y)) ++ plainTexts rest ox oy
  | _ :: rest => plainTexts rest ox oy

/-- Which way the money goes, as the screen says it: a line whose only text is the two
accounts' names, each its own text, with an arrow drawn between them (the font has no
arrow, so anything drawn there counts). The account on the left, the one on the right, and
the line's left, right and bottom. -/
def shownRoute (s : Step) : Option (String × String × Int × Int × Int) :=
  let texts := plainTexts s.screen
  let isName (l : String) : Bool := l == "CHECKING" || l == "SAVINGS"
  texts.findSome? fun (a, ax, ay, aw) =>
    if !isName a then none
    else match texts.filter fun (_, _, y, _) => y == ay with
      | [t, u] =>
        let (b, bx, _, bw) := if t.1 == a then u else t
        let gap := (bx - (ax + aw)).toNat
        let drawn := (List.range gap).any fun (i : Nat) => (List.range 5).any fun (j : Nat) =>
          pixel s.screen (ax + aw + (i : Int), ay + (j : Int)) != pixel s.screen (ax + aw, ay + 5)
        if isName b && a != b && ax + aw < bx && drawn then some (a, b, ax, bx + bw, ay) else none
      | _ => none

/-- Every button, labelled or not: its label in capitals, left, bottom, width, height. -/
def allButtons (items : List Value) (ox oy : Int := 0) : List (String × Int × Int × Int × Int) :=
  match items with
  | [] => []
  | .button x y w h l _ _ _ :: rest => ([(l.toUpper, ox + x, oy + y, w, h)]) ++ allButtons rest ox oy
  | .group x y _ _ kids :: rest => (allButtons kids (ox + x) (oy + y)) ++ allButtons rest ox oy
  | _ :: rest => allButtons rest ox oy

/-- The little swap button next to the route: at most 24 by 24, on the route's line, close
beside it, and labelled with an icon (no words) or just `SWAP`. Left, bottom, width, height. -/
def swapButtons (s : Step) : List (Int × Int × Int × Int) :=
  match shownRoute s with
  | none => []
  | some (_, _, left, right, y) =>
    (allButtons s.screen).filterMap fun (l, bx, by', w, h) =>
      let little := w ≤ 24 && h ≤ 24
      let beside := by' < y + 5 && y < by' + h
        && ((right ≤ bx && bx ≤ right + 16) || (bx + w ≤ left && left ≤ bx + w + 16))
      if little && beside && (l == "SWAP" || !l.toList.any Char.isAlphanum)
      then some (bx, by', w, h) else none

def routeWithSwapButton : Promise where
  text := "Wherever there are buttons for choosing how much to move, a line says just which way the money goes, like \"CHECKING → SAVINGS\", with a little swap button next to it: an icon or \"SWAP\", not a sentence. Tapping it turns the line around and leaves the button there. Money moves the way the line says."
  name := "route_with_swap_button"
  asked := "I think the \"from savings\" instead is still confusing. Maybe it does need to be a swap button or icon or something like that. It should just say \"checking → savings\" or something with a little swap button next to it, maybe an icon."
  holds tr :=
    let now := tr.now
    let before := tr.before.now
    let swapped := match now.did with
      | .tap (x, y) _ => (swapButtons before).any fun (bx, by', w, h) =>
          bx ≤ x && x < bx + w && by' ≤ y && y < by' + h
      | _ => false
    ((amountButtons now).isEmpty || !(swapButtons now).isEmpty)
      && (!swapped || (!(swapButtons now).isEmpty
        && match shownRoute before, shownRoute now with
          | some (a, b, _), some (a', b', _) => a == b' && b == a'
          | _, _ => false))
      && now.sent.all fun q =>
        !(q.server == "bank" && q.kind "Transfer") ||
          match shownRoute before with
          | some (a, b, _) => a == name (q.body.get "account") && b == name (q.body.get "to")
          | none => true

/-- The line asking how much to move: `HOW MUCH?`, or `AMOUNT:` with or without the amount
in the same text. -/
def amountPrompts (s : Step) : List (String × Int × Int × Int) :=
  (plainTexts s.screen).filter fun (l, _, _, _) => l == "HOW MUCH?" || l.startsWith "AMOUNT:"

/-- The amount chosen so far, as the screen says it: in the prompt itself, to its right, or
just below it. Buttons' labels don't count. -/
def shownAmount (s : Step) : Option Int :=
  (amountPrompts s).findSome? fun (l, x, y, w) =>
    let inside := if l.startsWith "AMOUNT:"
      then dollarsOf? (String.ofList ((l.toList.drop 7).filter (· != ' '))) else none
    let near := (plainTexts s.screen).filterMap fun (m, mx, my, mw) =>
      if (my == y && x + w ≤ mx) || (y - 16 ≤ my && my < y && mx < x + w && x < mx + mw)
      then dollarsOf? m else none
    inside <|> near.head?

def howMuchThenAmount : Promise where
  text := "Wherever there are buttons for choosing how much to move, the screen says \"HOW MUCH?\" or \"AMOUNT:\" and then the amount chosen so far, which is the amount that moves. It never says \"CHOOSE AN AMOUNT\"."
  name := "how_much_then_amount"
  asked := "Maybe instead of \"Choose an amount,\" it should say \"How much?\" or \"Amount:\" and then the amount."
  holds tr :=
    let now := tr.now
    let before := tr.before.now
    ((amountButtons now).isEmpty || (shownAmount now).isSome)
      && (now.labels.all fun l => !mentions l "CHOOSE AN AMOUNT")
      && now.sent.all fun q =>
        !(q.server == "bank" && q.kind "Transfer") || (amountButtons before).isEmpty
          || shownAmount before == some q.amount

def amountPromptAboveButtons : Promise where
  text := "Wherever there are buttons for choosing how much to move, the prompt for the amount (\"HOW MUCH?\" or \"AMOUNT:\") is above all of them, and never below."
  name := "amount_prompt_above_buttons"
  asked := "Also, it feels like \"Choose an amount\" should be above the buttons rather than below."
  holds tr :=
    let buttons := amountButtons tr.now
    let prompts := amountPrompts tr.now
    buttons.isEmpty
      || (!prompts.isEmpty && prompts.all fun (_, _, y, _) => buttons.all fun (_, by', h) => by' + h ≤ y)

/-- What the bank has said `a` held at the end of each day it has told us about: the
opening balance, and each transaction or confirmed transfer since, with its day. A transfer
happens on the latest day either account has reported. Nothing if `a`'s latest history failed. -/
def knownChanges (tr : Trace) (a : Value) : Option (Int × List (Int × Int)) :=
  let step := fun (st : Int × Option (Int × List (Int × Int))) (s : Step) =>
    let (today, k) := st
    match s.did with
    | .reply q r =>
      let ok := (r.get "ok").toBool
      if q.server != "bank" then st
      else if q.kind "Transfer" then
        if !ok then st
        else if q.about a then (today, k.map fun (o, ts) => (o, ts ++ [(today, -q.amount)]))
        else if (q.body.get "to").same a then
          (today, k.map fun (o, ts) => (o, ts ++ [(today, q.amount)]))
        else st
      else
        let today := if ok then max today (r.get "today").toInt else today
        if !q.about a then (today, k)
        else if ok then
          (today, some ((r.get "opening").toInt,
            (r.get "txns").toList.map fun t => ((t.get "day").toInt, (t.get "amount").toInt)))
        else if q.kind "History" then (today, none)
        else (today, k)
    | _ => st
  (tr.foldl step (0, none)).2

/-- The latest day the bank has reported for either account. -/
def latestDay (tr : Trace) : Int :=
  (tr.repliesFrom "bank").foldl (init := 0) fun d (q, r) =>
    if !q.kind "Transfer" && (r.get "ok").toBool then max d (r.get "today").toInt else d

/-- Checking and savings added together at the end of each of the last 30 days, oldest
first. Nothing unless both are known. -/
def combinedByDay (tr : Trace) : Option (List Int) :=
  match knownChanges tr checking, knownChanges tr savings with
  | some (o1, t1), some (o2, t2) =>
    let first := latestDay tr - 29
    some ((List.range 30).map fun (i : Nat) =>
      o1 + o2 + (((t1 ++ t2).filter fun (d, _) => d ≤ first + (i : Int)).map (·.2)).sum)
  | _, _ => none

/-- Every rectangle that isn't white, in screen coordinates: left, bottom, width, height. -/
def paintedRects (items : List Value) (ox oy : Int := 0) : List (Int × Int × Int × Int) :=
  match items with
  | [] => []
  | .rect x y w h c :: rest => (if c == .white then [] else [(ox + x, oy + y, w, h)]) ++ paintedRects rest ox oy
  | .group x y _ _ kids :: rest => (paintedRects kids (ox + x) (oy + y)) ++ paintedRects rest ox oy
  | _ :: rest => paintedRects rest ox oy

/-- The graph on screen, if there is one: for each of 30 equal days from its left edge to
its right, the top of what is drawn there (nothing for a day with nothing drawn). A graph
is rectangles at least half the screen wide together, not counting buttons, anything
behind text, and lines right across (axes and dividers). -/
def graphTops (s : Step) : Option (List (Option Int)) :=
  let buttons := buttonBoxes s.screen
  let texts := placed s.screen
  let rects := (paintedRects s.screen).filter fun (x, y, w, h) =>
    !(buttons.any fun (bx, by', bw, bh, _) =>
      x < bx + bw && bx < x + w && y < by' + bh && by' < y + h)
    && !(texts.any fun (l, tx, ty, tw) =>
      l != "" && x ≤ tx && tx + tw ≤ x + w && y ≤ ty && ty + 5 ≤ y + h)
  let isLine : Int × Int × Int × Int → Bool := fun (_, _, w, h) => h ≤ 1 && 48 ≤ w
  let bars := rects.filter fun r => !isLine r && 0 < r.2.2.1 && 0 < r.2.2.2
  match bars with
  | [] => none
  | (_, y0, _, h0) :: _ =>
    let low := bars.foldl (fun m (_, y, _, _) => min m y) y0
    let high := bars.foldl (fun m (_, y, _, h) => max m (y + h)) (y0 + h0)
    let parts := bars ++ rects.filter fun r => isLine r && low - 1 ≤ r.2.1 && r.2.1 ≤ high
    let left : Int := parts.foldl (fun m (x, _, _, _) => min m x) 1000
    let right : Int := parts.foldl (fun m (x, _, w, _) => max m (x + w)) 0
    if right - left < 48 then none
    else some ((List.range 30).map fun (i : Nat) =>
      let x := left + (2 * (i : Int) + 1) * (right - left) / 60
      (bars.filter fun (bx, _, bw, _) => bx ≤ x && x < bx + bw).foldl (init := none)
        fun m (_, y, _, h) => some (max (m.getD (y + h)) (y + h)))

def graphIsCombined : Promise where
  text := "The graph shows checking and savings added together, day by day over the last 30 days (evenly spaced, today at the right): it is higher where the combined balance was higher, and level where that didn't change. There is never a graph of one account alone, even while the other is loading."
  name := "graph_is_combined"
  asked := "Does feel a little weird to see. It feels like the graph wants to be, \"Don't you want to know your combined savings rather than each individually?\" because it's a little, I don't know."
  holds tr :=
    match graphTops tr.now with
    | none => true
    | some tops =>
      match combinedByDay tr with
      | none => false
      | some balances =>
        let days := (balances.zip tops).filterMap fun (b, t) => t.map fun t => (b, t)
        days.all fun (b, t) => days.all fun (b', t') =>
          if b == b' then t == t' else if b < b' then t ≤ t' else t' ≤ t

def moveWithinBalance : Promise where
  text := "A move never exceeds what the account holds."
  name := "move_within_balance"
  asked := "Interesting that the UI doesn't let me move more than I have. That's nice."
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

/-- Is an arrow drawn on the line at `y`, between `x` and `x'`? (The font has none.) It is a
row of at least 3 pixels that stand out from what is behind both ends. -/
def arrowBetween (s : Step) (x x' y : Int) : Bool :=
  let back := pixel s.screen (x, y)
  let gap := (x' - x).toNat
  gap ≤ 24 && back == pixel s.screen (x' - 1, y)
    && (List.range 5).any fun (j : Nat) =>
      3 ≤ ((List.range gap).filter fun (i : Nat) =>
        pixel s.screen (x + (i : Int), y + (j : Int)) != back).length

/-- The words on the lines around the one at `y`, buttons' labels included, in reading
order and in capitals. An arrow drawn between two texts reads as `TO`. -/
def wordsAround (s : Step) (y : Int) : String :=
  let texts := ((placed s.screen).filter fun (l, _, y', _) =>
    l != "" && y - 40 ≤ y' && y' ≤ y + 40).mergeSort fun a b =>
      b.2.2.1 < a.2.2.1 || (a.2.2.1 == b.2.2.1 && a.2.1 ≤ b.2.1)
  let nexts := (texts.drop 1).map some ++ [none]
  " ".intercalate ((texts.zip nexts).map fun ((l, x, ty, w), next) =>
    match next with
    | some (_, x', ty', _) =>
      if ty == ty' && arrowBetween s (x + w) x' ty then l.toUpper ++ " TO" else l.toUpper
    | none => l.toUpper)

/-- Where the screen says a move was made: the line of each text starting `MOVED`, except
in a list of transactions (beside a day). -/
def movedLines (s : Step) : List Int :=
  let texts := placed s.screen
  texts.filterMap fun (l, _, y, _) =>
    if l.toUpper.startsWith "MOVED"
        && !(texts.any fun (d, _, y', _) => y' == y && (daysAgo? d.toUpper).isSome)
    then some y else none

def movedSaysWhere : Promise where
  text := "When the bank confirms a move, the screen says \"MOVED\", and wherever it says that, on any page, it also says which account the money came from and which it went to, right there with it: like \"FROM CHECKING TO SAVINGS\" or \"CHECKING → SAVINGS\"."
  name := "moved_says_where"
  asked := "And the confirmation screen just says \"moved,\" and it probably should tell you moved where to where."
  holds tr :=
    let now := tr.now
    let lines := movedLines now
    let confirmed := match now.did with
      | .reply q r => q.server == "bank" && q.kind "Transfer" && (r.get "ok").toBool
      | _ => false
    (!confirmed || !lines.isEmpty)
      && lines.all fun y =>
        match (transfers tr).getLast? with
        | none => false
        | some q =>
          let words := wordsAround now y
          let says (a b : String) : Bool :=
            mentions words (a ++ " TO " ++ b) || mentions words ("TO " ++ b ++ " FROM " ++ a)
          let source := name (q.body.get "account")
          let target := name (q.body.get "to")
          says source target && !says target source

/-- The account a move is being set up from, when the bank has said it holds nothing: the
left of the route, with its swap button beside it. -/
def emptySource (tr : Trace) : Option String :=
  if (swapButtons tr.now).isEmpty then none
  else match shownRoute tr.now, known tr checking, known tr savings with
    | some (a, _, _), some c, some v =>
      if (if a == "CHECKING" then c else v) == 0 then some a else none
    | _, _, _ => none

def emptyAccountSaysEmpty : Promise where
  text := "While a move is being set up from an account that holds nothing, the screen says so by name, as \"SAVINGS IS EMPTY\" or \"SAVINGS HAS ZERO BALANCE\" (or the same of checking). No screen ever says an account has \"NO MONEY\"."
  name := "empty_account_says_empty"
  asked := "It says \"savings has no money.\" I think it should say \"savings is empty\" or \"savings has zero balance,\" or something like that. \"Savings has no money\" is a little funny in its construction."
  holds tr :=
    -- Joined, so that a sentence may run over two lines.
    let words := " ".intercalate tr.now.labels
    !mentions words "NO MONEY"
      && match emptySource tr with
        | none => true
        | some a => [" IS EMPTY", " HAS ZERO BALANCE", " HAS A ZERO BALANCE"].any fun says =>
            mentions words (a ++ says)

/-- How many days ago a text says, as `TODAY`, `YESTERDAY`, `3D AGO` or `3 DAYS AGO`. -/
def daysBack? (l : String) : Option Int :=
  if l == "TODAY" then some 0
  else if l == "YESTERDAY" then some 1
  else [" DAYS AGO", " DAY AGO", "D AGO"].findSome? fun ending =>
    let n := ((l.splitOn ending).headD "")
    if l == n ++ ending && !n.isEmpty && n.all Char.isDigit then some n.toNat! else none

/-- The transactions listed on screen, top to bottom: how many days ago each was, and its
amount as written. A transaction is a line with a day and, to its right, an amount. -/
def listedTransactions (s : Step) : List (Int × String) :=
  let texts := plainTexts s.screen
  let rows := texts.filterMap fun (l, x, y, _) =>
    match daysBack? l, texts.find? fun (m, mx, my, _) => my == y && x < mx && (dollarsOf? m).isSome with
    | some d, some (m, _) => some (y, d, m)
    | _, _ => none
  (rows.mergeSort fun a b => b.1 ≤ a.1).map (·.2)

/-- What a list of transactions could be of: checking, savings, or both together. Each
change from the last 30 days, newest day first: how many days ago, and the amount. -/
def recentChanges (tr : Trace) : List (List (Int × Int)) :=
  let today := latestDay tr
  let c := (knownChanges tr checking).map (·.2)
  let v := (knownChanges tr savings).map (·.2)
  let both := match c, v with
    | some c, some v => some (c ++ v)
    | _, _ => none
  [c, v, both].filterMap fun changes => changes.map fun ts =>
    ((ts.map fun (d, n) => (today - d, n)).filter fun (d, _) => 0 ≤ d && d ≤ 29).mergeSort
      fun a b => a.1 ≤ b.1

/-- Does the text end in a count out of a total, like `LATEST 5 OF 30`? -/
def countsOutOf (l : String) : Bool :=
  match (l.toUpper.splitOn " OF ").reverse with
  | n :: _ :: _ => !n.isEmpty && n.all Char.isDigit
  | _ => false

def daysTrailToday : Promise where
  text := "Days are counted back from today, and move along as days pass. The graph's days are marked with how long ago they were: \"29 DAYS AGO\" at the left and \"TODAY\" at the right, on one line. Each listed transaction says how many days ago it really was, starting from the newest. No screen counts transactions or days out of a total (\"LATEST 5 OF 30\"), which climbs to 30 and stays there."
  name := "days_trail_today"
  asked := "Also, I think the way that days are modeled, that there's only 30 of them total, is sort of silly. It should be more like the trailing days should be 19 days ago, rather than just advancing to 30 and staying there forever?"
  holds tr :=
    let now := tr.now
    let texts := plainTexts now.screen
    let days := (listedTransactions now).map (·.1)
    ((graphTops now).isNone || texts.any fun (l, x, y, w) =>
        daysBack? l == some 29 && texts.any fun (m, mx, my, _) => my == y && m == "TODAY" && x + w < mx)
      && (days.isEmpty || (recentChanges tr).any fun ts => days.isPrefixOf (ts.map (·.1)))
      && now.labels.all fun l => !countsOutOf l

def additionsAndSubtractions : Promise where
  text := "The listed transactions show both additions and subtractions, as the bank reports them: money in starts with \"+\" and money out with \"-\", each with its real amount."
  name := "additions_and_subtractions"
  asked := "I also think you should simulate both additions and subtractions."
  holds tr :=
    let listed := listedTransactions tr.now
    let rows := listed.filterMap fun (d, m) => (dollarsOf? m).map fun n => (d, n)
    (listed.all fun (_, m) => match dollarsOf? m with
        | some n => n == 0 || m.startsWith (if 0 < n then "+" else "-")
        | none => true)
      && (rows.isEmpty || (recentChanges tr).any fun ts =>
        rows.all fun r => rows.count r ≤ ts.count r)

/-- Is the screen about a move that was sent: under way, made or refused? Not one with a
graph, transactions or buttons for choosing an amount. -/
def aboutSentMove (tr : Trace) : Bool :=
  let now := tr.now
  !(transfers tr).isEmpty
    && (now.labels.any fun l => l.toUpper.startsWith "MOVED" || l.toUpper.startsWith "MOVING"
      || mentions l "NOT MOVE" || mentions l "MOVE FAILED")
    && (graphTops now).isNone && (listedTransactions now).isEmpty && (amountButtons now).isEmpty

/-- May the failure screen say `l`? The title, the message, the button, and, once a move
has been sent, how it went and between which accounts. -/
def onFailureScreen (tr : Trace) (l : String) : Bool :=
  l == "" || l == "MY BANK" || l == "FAILED TO LOAD ACCOUNT" || l == "TRY AGAIN"
    || (!(transfers tr).isEmpty
      && (l.startsWith "MOVED " || l.startsWith "MOVING " || l == "MOVE FAILED"
        || ["CHECKING", "SAVINGS", "TO", "CHECKING TO SAVINGS", "SAVINGS TO CHECKING"].any
          fun r => l == r || l == "FROM " ++ r || l == "TO " ++ r))

def failureIsOneScreen : Promise where
  text := "When either account fails to load, the whole screen is just \"FAILED TO LOAD ACCOUNT\" and a \"TRY AGAIN\" button: no balances, graph, transactions or other messages, only the title \"MY BANK\" if wanted. Tapping \"TRY AGAIN\" asks the bank again for every account that failed. If a move was sent, that screen may also say how it went (\"MOVING $5\", \"MOVED $5\" and from where to where, \"MOVE FAILED\"), and the move may keep its own page, saying \"MOVING\", \"MOVED\", \"DID NOT MOVE\" or \"MOVE FAILED\"."
  name := "failure_is_one_screen"
  asked := "That's a pretty terrible screen, that it should just be a \"failed to loan account, try again\" kind of thing."
  holds tr :=
    let now := tr.now
    let before := tr.before
    let says := now.shows "FAILED TO LOAD ACCOUNT"
    let retried := before.now.shows "FAILED TO LOAD ACCOUNT" && now.tapped == some "TRY AGAIN"
    let asksFor (a : Value) : Bool :=
      now.sent.any fun q => q.server == "bank" && q.kind "History" && q.about a
    (!says || ((now.labels.all (onFailureScreen tr)) && (graphTops now).isNone
        && (labelledButtons now.screen).any (·.1 == "TRY AGAIN")))
      && (!(accounts.any (failedNow tr)) || says || aboutSentMove tr)
      && (!retried || (accounts.any asksFor
        && accounts.all fun a => !failedNow before a || asksFor a))

/-- The latest history the bank has sent for `a`, or its failure to send one, and whether
a move was under way when it came. (A failed watch leaves the last history standing.) -/
def latestHistory (tr : Trace) (a : Value) : Option (Value × Bool) :=
  let isHistory : Step → Bool := fun s => match s.did with
    | .reply q r => q.server == "bank" && q.about a
        && (q.kind "History" || (q.kind "Watch" && (r.get "ok").toBool))
    | _ => false
  match tr.reverse.dropWhile (!isHistory ·) with
  | [] => none
  | s :: earlier => match s.did with
    | .reply _ r => some (r, !(unanswered earlier.reverse).isEmpty)
    | _ => none

/-- Has `a`'s history been asked for and not answered yet? -/
def beingAsked (tr : Trace) (a : Value) : Bool :=
  (tr.sentTo "bank").any fun q => q.kind "History" && q.about a && (tr.replyTo q).isNone

/-- A history that can't be right: a transaction from the future, from before the 30 days
it covers, or from before the account opened. -/
def cannotBeRight (r : Value) : Bool :=
  let today := (r.get "today").toInt
  (r.get "ok").toBool && (today < 0 || (r.get "txns").toList.any fun t =>
    let d := (t.get "day").toInt
    d < 0 || d < today - 29 || today < d)

/-- A history nobody could doubt: it can be right, isn't overdrawn, and has no more than
$9,999,999 in it. -/
def isSound (r : Value) : Bool :=
  let amounts := (r.get "opening").toInt :: (r.get "txns").toList.map (·.get "amount" |>.toInt)
  (r.get "ok").toBool && !cannotBeRight r && 0 ≤ reported r
    && (amounts.map fun n => (n.natAbs : Int)).sum ≤ 9999999

/-- Is there no doubt what `a` holds? Its latest history is sound, it isn't being asked for
again, and it didn't come during a move (when it may or may not include the move). -/
def isCertain (tr : Trace) (a : Value) : Bool :=
  !beingAsked tr a && match latestHistory tr a with
    | some (r, duringMove) => isSound r && !duringMove
    | none => false

/-- Does a button's label (in capitals) offer to move money? -/
def offersMove (l : String) : Bool := mentions l "MOVE" || mentions l "TRANSFER"

/-- Is this the home screen? What is on screen until the first tap, and after that any
screen with a graph, transactions or the failure message, or a button offering to move
money where no move is being set up. -/
def isHome (tr : Trace) : Bool :=
  let now := tr.now
  (tr.all fun s => match s.did with | .tap _ _ => false | _ => true)
    || (graphTops now).isSome || !(listedTransactions now).isEmpty
    || now.shows "FAILED TO LOAD ACCOUNT"
    || ((labelledButtons now.screen).any (offersMove ·.1)
      && (swapButtons now).isEmpty && (amountButtons now).isEmpty)

def showsBothBalances : Promise where
  text := "The home screen, which the app opens on, shows what checking holds and what savings holds: \"CHECKING\" and \"SAVINGS\", each with its balance beside or just below it, as the bank last reported it plus any move confirmed since. Each is there as soon as the bank has sent it, unless either account failed to load; it may be missing only while it is being asked for again or a move leaves it in doubt."
  name := "shows_both_balances"
  asked := "Show my checking and savings balances"
  holds tr :=
    let noneFailed := accounts.all fun a => match latestHistory tr a with
      | some (r, _) => isSound r
      | none => true
    !(isHome tr && noneFailed) || accounts.all fun a =>
      !isCertain tr a || match known tr a with
        | some k => (tr.now.amountsAfter (name a)).contains k
        | none => true

def showsRecentTransactions : Promise where
  text := "Once both accounts have loaded, the home screen lists recent transactions, of checking, of savings or of both: each on its own line, with its day at the left and its amount to the right. At least the two newest are listed, or all of them if there are fewer."
  name := "shows_recent_transactions"
  asked := "and my recent transactions"
  holds tr :=
    let rows := (listedTransactions tr.now).filterMap fun (d, m) =>
      (dollarsOf? m).map fun n => (d, n)
    !(isHome tr && accounts.all (isCertain tr)) || (recentChanges tr).any fun ts =>
      min 2 ts.length ≤ rows.length && rows.all fun r => rows.count r ≤ ts.count r

def showsGraph : Promise where
  text := "Once both accounts have loaded, the home screen has a graph of the balance over time, unless there was no money on any of the days it would show."
  name := "shows_graph"
  asked := "and a graph of my balance over time."
  holds tr :=
    !(isHome tr && accounts.all (isCertain tr)) || (graphTops tr.now).isSome
      || match combinedByDay tr with
        | some balances => balances.all (· ≤ 0)
        | none => true

def badDataIsNotShown : Promise where
  text := "When the bank sends a history that can't be right, with a transaction from the future, from before the 30 days it covers or from before the account opened, nothing worked out from it is ever shown: no balance for that account, no total, no graph and none of its transactions. It counts as failing to load: the screen says \"FAILED TO LOAD ACCOUNT\", unless the account is being asked for again, a move is under way, or the screen is about a move that was sent."
  name := "bad_data_is_not_shown"
  asked := "The data comes from the bank's server, which sometimes sends bad data."
  holds tr :=
    let now := tr.now
    let isBad (a : Value) : Bool := match latestHistory tr a with
      | some (r, _) => cannotBeRight r
      | none => false
    let rows := (listedTransactions now).filterMap fun (d, m) =>
      (dollarsOf? m).map fun n => (d, n)
    -- Transactions may still be listed if they are all the other account's.
    let areOf (a : Value) : Bool := !isBad a && match knownChanges tr a with
      | some (_, ts) => rows.all fun (d, n) => ts.contains (latestDay tr - d, n)
      | none => false
    accounts.all fun a => !isBad a ||
      ((now.amountsAfter (name a)).isEmpty && (now.amountsAfter "TOTAL").isEmpty
        && (graphTops now).isNone && (rows.isEmpty || accounts.any areOf)
        && (now.shows "FAILED TO LOAD ACCOUNT" || beingAsked tr a
          || !(unanswered tr).isEmpty || aboutSentMove tr))

def canMoveMoney : Promise where
  text := "Money can be moved between checking and savings. Once both accounts have loaded, the home screen has a button that says \"MOVE\" or \"TRANSFER\" (unless a move is under way), and tapping it starts setting up a move, with the line that says which way the money goes. From an account that holds money there are buttons for choosing how much; tapping one like \"+10\" raises the amount, up to what the account holds. Once an amount is chosen there is a button that says \"MOVE\" or \"TRANSFER\", and tapping it asks the bank for exactly that move, once. Money never moves without a tap."
  name := "can_move_money"
  asked := "Let me move money between checking and savings."
  holds tr :=
    let now := tr.now
    let past := tr.before
    let before := past.now
    let loaded (t : Trace) : Bool := accounts.all (isCertain t)
    let offers (s : Step) : Bool := (labelledButtons s.screen).any (offersMove ·.1)
    let sent := now.sent.filter fun q => q.server == "bank" && q.kind "Transfer"
    let tapped := (now.tapped.getD "").toUpper
    let holding (t : Trace) (a : String) : Int :=
      (known t (if a == "CHECKING" then checking else savings)).getD 0
    -- The move set up on a screen, if it could be made: from, to and how much.
    let ready (t : Trace) : Option (String × String × Int) :=
      if !loaded t || (amountButtons t.now).isEmpty then none
      else match shownRoute t.now, shownAmount t.now with
        | some (a, b, _), some n => if 0 < n && n ≤ holding t a then some (a, b, n) else none
        | _, _ => none
    let homeOffers := !(isHome tr && loaded tr && (unanswered tr).isEmpty) || offers now
    let starts := !(isHome past && loaded past && (transfers past).isEmpty && offersMove tapped
        && (swapButtons before).isEmpty && (amountButtons before).isEmpty)
      || (shownRoute now).isSome
    let choosable := !loaded tr || (swapButtons now).isEmpty || match shownRoute now with
      | some (a, _) => holding tr a ≤ 0 || !(amountButtons now).isEmpty
      | none => true
    let raises := !(loaded past && tapped.startsWith "+"
        && (amountButtons before).any (·.1 == tapped))
      || match shownRoute before, shownAmount before, shownAmount now with
        | some (a, _), some n, some n' => holding past a ≤ n || (n < n' && n' ≤ holding past a)
        | _, _, _ => false
    let sendable := (ready tr).isNone || offers now
    let sends := !offersMove tapped || match ready past with
      | some (a, b, n) => sent.length == 1 && sent.all fun q =>
          a == name (q.body.get "account") && b == name (q.body.get "to") && q.amount == n
      | none => true
    homeOffers && starts && choosable && raises && sendable && sends
      && (sent.isEmpty || (now.tapped.isSome && sent.length == 1))

def explicit : List Promise :=
  [buttonsAreRounded, graphIsCombined, routeWithSwapButton, howMuchThenAmount,
   amountPromptAboveButtons, moveWithinBalance, movedSaysWhere, emptyAccountSaysEmpty,
   daysTrailToday, additionsAndSubtractions, failureIsOneScreen, showsBothBalances,
   showsRecentTransactions, showsGraph, badDataIsNotShown, canMoveMoney]

def all : List Promise := explicit ++ implicit

end Promises.Bank
