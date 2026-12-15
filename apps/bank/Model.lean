-- Generated from .sprout source by Sprout.Emit. Do not edit.
import Sprout.Model

namespace Bank
open Sprout Sprout.Clean

set_option linter.unusedVariables false

inductive Page where
  | Home
  | Move
  deriving DecidableEq, Repr, Inhabited

def Page.toValue : Page → Value
  | .Home => .tag "Page" "Home"
  | .Move => .tag "Page" "Move"

inductive Status where
  | Loading
  | Ready
  | Failed
  deriving DecidableEq, Repr, Inhabited

def Status.toValue : Status → Value
  | .Loading => .tag "Status" "Loading"
  | .Ready => .tag "Status" "Ready"
  | .Failed => .tag "Status" "Failed"

inductive Feed where
  | Live
  | Stopped
  deriving DecidableEq, Repr, Inhabited

def Feed.toValue : Feed → Value
  | .Live => .tag "Feed" "Live"
  | .Stopped => .tag "Feed" "Stopped"

inductive Stage where
  | Choosing
  | Sending
  | Done
  | Refused
  deriving DecidableEq, Repr, Inhabited

def Stage.toValue : Stage → Value
  | .Choosing => .tag "Stage" "Choosing"
  | .Sending => .tag "Stage" "Sending"
  | .Done => .tag "Stage" "Done"
  | .Refused => .tag "Stage" "Refused"

inductive Msg where
  | ShowChecking
  | ShowSavings
  | Retry
  | OpenMove
  | GoHome
  | Finish
  | Again
  | Swap
  | Add1
  | Add10
  | Add100
  | Add1000
  | Clear
  | All
  | Send
  deriving DecidableEq, Repr, Inhabited

def Msg.toValue : Msg → Value
  | .ShowChecking => .tag "Msg" "ShowChecking"
  | .ShowSavings => .tag "Msg" "ShowSavings"
  | .Retry => .tag "Msg" "Retry"
  | .OpenMove => .tag "Msg" "OpenMove"
  | .GoHome => .tag "Msg" "GoHome"
  | .Finish => .tag "Msg" "Finish"
  | .Again => .tag "Msg" "Again"
  | .Swap => .tag "Msg" "Swap"
  | .Add1 => .tag "Msg" "Add1"
  | .Add10 => .tag "Msg" "Add10"
  | .Add100 => .tag "Msg" "Add100"
  | .Add1000 => .tag "Msg" "Add1000"
  | .Clear => .tag "Msg" "Clear"
  | .All => .tag "Msg" "All"
  | .Send => .tag "Msg" "Send"

inductive Account where
  | Checking
  | Savings
  deriving DecidableEq, Repr, Inhabited

def Account.toValue : Account → Value
  | .Checking => .tag "Account" "Checking"
  | .Savings => .tag "Account" "Savings"

inductive Kind where
  | History
  | Transfer
  | Watch
  deriving DecidableEq, Repr, Inhabited

def Kind.toValue : Kind → Value
  | .History => .tag "Kind" "History"
  | .Transfer => .tag "Kind" "Transfer"
  | .Watch => .tag "Kind" "Watch"

structure Entry where
  «day» : Int
  «amount» : Int
  «moved» : Bool
  deriving DecidableEq, Repr, Inhabited

def Entry.toValue (x : Entry) : Value :=
  .record "Entry" [("day", (Value.int x.«day»)), ("amount", (Value.int x.«amount»)), ("moved", (Value.bool x.«moved»))]

structure Moved where
  «amount» : Int
  «day» : Int
  «after» : Int
  «found» : Bool
  deriving DecidableEq, Repr, Inhabited

def Moved.toValue (x : Moved) : Value :=
  .record "Moved" [("amount", (Value.int x.«amount»)), ("day", (Value.int x.«day»)), ("after", (Value.int x.«after»)), ("found", (Value.bool x.«found»))]

structure Ledger where
  «status» : Status
  «feed» : Feed
  «today» : Int
  «version» : Int
  «opening» : Int
  «entries» : List (Entry)
  «seen» : Int
  «moves» : List (Moved)
  deriving DecidableEq, Repr, Inhabited

def Ledger.toValue (x : Ledger) : Value :=
  .record "Ledger" [("status", (Status.toValue x.«status»)), ("feed", (Feed.toValue x.«feed»)), ("today", (Value.int x.«today»)), ("version", (Value.int x.«version»)), ("opening", (Value.int x.«opening»)), ("entries", (Value.list (x.«entries».map fun v => (Entry.toValue v)))), ("seen", (Value.int x.«seen»)), ("moves", (Value.list (x.«moves».map fun v => (Moved.toValue v))))]

structure State where
  «page» : Page
  «shown» : Account
  «checking» : Ledger
  «savings» : Ledger
  «stage» : Stage
  «from» : Account
  «amount» : Int
  deriving DecidableEq, Repr, Inhabited

def State.toValue (x : State) : Value :=
  .record "State" [("page", (Page.toValue x.«page»)), ("shown", (Account.toValue x.«shown»)), ("checking", (Ledger.toValue x.«checking»)), ("savings", (Ledger.toValue x.«savings»)), ("stage", (Stage.toValue x.«stage»)), ("from", (Account.toValue x.«from»)), ("amount", (Value.int x.«amount»))]

structure Point where
  «day» : Int
  «balance» : Int
  deriving DecidableEq, Repr, Inhabited

def Point.toValue (x : Point) : Value :=
  .record "Point" [("day", (Value.int x.«day»)), ("balance", (Value.int x.«balance»))]

structure BankRequest where
  «kind» : Kind
  «account» : Account
  «to» : Account
  «amount» : Int
  «since» : Int
  deriving DecidableEq, Repr, Inhabited

def BankRequest.toValue (x : BankRequest) : Value :=
  .record "BankRequest" [("kind", (Kind.toValue x.«kind»)), ("account", (Account.toValue x.«account»)), ("to", (Account.toValue x.«to»)), ("amount", (Value.int x.«amount»)), ("since", (Value.int x.«since»))]

structure Txn where
  «day» : Int
  «amount» : Int
  deriving DecidableEq, Repr, Inhabited

def Txn.toValue (x : Txn) : Value :=
  .record "Txn" [("day", (Value.int x.«day»)), ("amount", (Value.int x.«amount»))]

structure BankReply where
  «ok» : Bool
  «version» : Int
  «today» : Int
  «opening» : Int
  «txns» : List (Txn)
  deriving DecidableEq, Repr, Inhabited

def BankReply.toValue (x : BankReply) : Value :=
  .record "BankReply" [("ok", (Value.bool x.«ok»)), ("version", (Value.int x.«version»)), ("today", (Value.int x.«today»)), ("opening", (Value.int x.«opening»)), ("txns", (Value.list (x.«txns».map fun v => (Txn.toValue v))))]

structure BankServer where
  «day» : Int
  «version» : Int
  «checking» : List (Txn)
  «savings» : List (Txn)
  deriving DecidableEq, Repr, Inhabited

def BankServer.toValue (x : BankServer) : Value :=
  .record "BankServer" [("day", (Value.int x.«day»)), ("version", (Value.int x.«version»)), ("checking", (Value.list (x.«checking».map fun v => (Txn.toValue v)))), ("savings", (Value.list (x.«savings».map fun v => (Txn.toValue v))))]

structure BankStep where
  «server» : BankServer
  «answered» : Bool
  «reply» : BankReply
  deriving DecidableEq, Repr, Inhabited

def BankStep.toValue (x : BankStep) : Value :=
  .record "BankStep" [("server", (BankServer.toValue x.«server»)), ("answered", (Value.bool x.«answered»)), ("reply", (BankReply.toValue x.«reply»))]

structure Ctx where
  «bank» : List BankRequest
  deriving DecidableEq, Repr, Inhabited

def «history_of» («a» : Account) : Except String (BankRequest) := do
  return ({ «kind» := Kind.History, «account» := «a», «to» := «a», «amount» := (0 : Int), «since» := (0 : Int) } : BankRequest)

def «no_ledger» («s» : Status) : Except String (Ledger) := do
  return ({ «status» := «s», «feed» := Feed.Live, «today» := (0 : Int), «version» := (0 : Int), «opening» := (0 : Int), «entries» := [], «seen» := (0 : Int), «moves» := [] } : Ledger)

def «init» («ctx» : Ctx) : Except String ((State × Ctx)) := do
  let mut «ctx» := «ctx»
  «ctx» := { «ctx» with «bank» := («ctx»).«bank» ++ [(← «history_of» Account.Checking)] }
  «ctx» := { «ctx» with «bank» := («ctx»).«bank» ++ [(← «history_of» Account.Savings)] }
  return (({ «page» := Page.Home, «shown» := Account.Checking, «checking» := (← «no_ledger» Status.Loading), «savings» := (← «no_ledger» Status.Loading), «stage» := Stage.Choosing, «from» := Account.Checking, «amount» := (0 : Int) } : State), «ctx»)

def «watch» («a» : Account) («since» : Int) : Except String (BankRequest) := do
  return ({ «kind» := Kind.Watch, «account» := «a», «to» := «a», «amount» := (0 : Int), «since» := «since» } : BankRequest)

def «broken» («l» : Ledger) : Except String (Bool) := do
  return (decide ((«l»).«status» = Status.Failed))

def «ledger» («st» : State) («a» : Account) : Except String (Ledger) := do
  if (decide («a» = Account.Checking)) then
    return («st»).«checking»
  return («st»).«savings»

def «set_ledger» («st» : State) («a» : Account) («l» : Ledger) : Except String ((Unit × State)) := do
  let mut «st» := «st»
  if (decide («a» = Account.Checking)) then
    «st» := { «st» with «checking» := «l» }
  else
    «st» := { «st» with «savings» := «l» }
  return ((), «st»)

def «blank» («l» : Ledger) («s» : Status) : Except String (Ledger) := do
  let mut «out» := (← «no_ledger» «s»)
  «out» := { «out» with «moves» := («l»).«moves» }
  return «out»

def «resume» («st» : State) («ctx» : Ctx) : Except String ((Unit × State × Ctx)) := do
  let mut «st» := «st»
  let mut «ctx» := «ctx»
  for «a» in [Account.Checking, Account.Savings] do
    let mut «l» := (← «ledger» «st» «a»)
    if (decide ((«l»).«feed» = Feed.Stopped)) then
      «l» := { «l» with «feed» := Feed.Live }
      let (_, out2_0) ← «set_ledger» «st» «a» «l»
      «st» := out2_0
      «ctx» := { «ctx» with «bank» := («ctx»).«bank» ++ [(← «history_of» «a»)] }
  return ((), «st», «ctx»)

def «other» («a» : Account) : Except String (Account) := do
  if (decide («a» = Account.Checking)) then
    return Account.Savings
  return Account.Checking

def «balance» («l» : Ledger) : Except String (Int) := do
  let mut «total» := («l»).«opening»
  for «e» in («l»).«entries» do
    «total» := (← chk («total» + («e»).«amount»))
  return «total»

def «biggest» : Except String (Int) := do
  return (9999999 : Int)

def «most_movable» («st» : State) : Except String (Int) := do
  return (max (0 : Int) (min (← «balance» (← «ledger» «st» («st»).«from»)) (← «biggest»)))

def «add_amount» («st» : State) («n» : Int) : Except String ((Unit × State)) := do
  let mut «st» := «st»
  «st» := { «st» with «amount» := (min (← chk ((«st»).«amount» + «n»)) (← «most_movable» «st»)) }
  return ((), «st»)

def «both_ready» («st» : State) : Except String (Bool) := do
  return ((decide (((«st»).«checking»).«status» = Status.Ready)) && (decide (((«st»).«savings»).«status» = Status.Ready)))

def «can_send» («st» : State) : Except String (Bool) := do
  return ((((← «both_ready» «st») && (decide ((«st»).«stage» = Stage.Choosing))) && (decide ((«st»).«amount» > (0 : Int)))) && (decide ((«st»).«amount» ≤ (← «most_movable» «st»))))

def «update» («st» : State) («m» : Msg) («ctx» : Ctx) : Except String ((State × Ctx)) := do
  let mut «ctx» := «ctx»
  let mut «next» := «st»
  if (decide («m» = Msg.ShowChecking)) then
    «next» := { «next» with «shown» := Account.Checking }
  else
    if (decide («m» = Msg.ShowSavings)) then
      «next» := { «next» with «shown» := Account.Savings }
    else
      if (decide («m» = Msg.Retry)) then
        for «a» in [Account.Checking, Account.Savings] do
          if (← «broken» (← «ledger» «st» «a»)) then
            let (_, out1_0) ← «set_ledger» «next» «a» (← «blank» (← «ledger» «st» «a») Status.Loading)
            «next» := out1_0
            «ctx» := { «ctx» with «bank» := («ctx»).«bank» ++ [(← «history_of» «a»)] }
        if (decide ((«st»).«stage» ≠ Stage.Sending)) then
          let (_, out2_0, out2_1) ← «resume» «next» «ctx»
          «next» := out2_0
          «ctx» := out2_1
      else
        if (decide («m» = Msg.OpenMove)) then
          «next» := { «next» with «page» := Page.Move }
          if (decide ((«st»).«stage» = Stage.Choosing)) then
            «next» := { «next» with «from» := («st»).«shown» }
            «next» := { «next» with «amount» := (0 : Int) }
        else
          if (decide («m» = Msg.GoHome)) then
            «next» := { «next» with «page» := Page.Home }
          else
            if (decide («m» = Msg.Finish)) then
              «next» := { «next» with «page» := Page.Home }
              «next» := { «next» with «stage» := Stage.Choosing }
              «next» := { «next» with «amount» := (0 : Int) }
            else
              if (decide («m» = Msg.Again)) then
                «next» := { «next» with «stage» := Stage.Choosing }
              else
                if (decide («m» = Msg.Swap)) then
                  «next» := { «next» with «from» := (← «other» («st»).«from») }
                  «next» := { «next» with «amount» := (min («st»).«amount» (← «most_movable» «next»)) }
                else
                  if (decide («m» = Msg.Add1)) then
                    let (_, out1_0) ← «add_amount» «next» (1 : Int)
                    «next» := out1_0
                  else
                    if (decide («m» = Msg.Add10)) then
                      let (_, out1_0) ← «add_amount» «next» (10 : Int)
                      «next» := out1_0
                    else
                      if (decide («m» = Msg.Add100)) then
                        let (_, out1_0) ← «add_amount» «next» (100 : Int)
                        «next» := out1_0
                      else
                        if (decide («m» = Msg.Add1000)) then
                          let (_, out1_0) ← «add_amount» «next» (1000 : Int)
                          «next» := out1_0
                        else
                          if (decide («m» = Msg.Clear)) then
                            «next» := { «next» with «amount» := (0 : Int) }
                          else
                            if (decide («m» = Msg.All)) then
                              «next» := { «next» with «amount» := (← «most_movable» «st») }
                            else
                              if (decide («m» = Msg.Send)) then
                                if (← «can_send» «st») then
                                  «next» := { «next» with «stage» := Stage.Sending }
                                  «ctx» := { «ctx» with «bank» := («ctx»).«bank» ++ [({ «kind» := Kind.Transfer, «account» := («st»).«from», «to» := (← «other» («st»).«from»), «amount» := («st»).«amount», «since» := (0 : Int) } : BankRequest)] }
  return («next», «ctx»)

def «believable» («n» : Int) : Except String (Bool) := do
  return ((decide («n» ≥ (← chk ((0 : Int) - (← «biggest»))))) && (decide («n» ≤ (← «biggest»))))

def «none_found» («moves» : List (Moved)) : Except String (List (Moved)) := do
  let mut «out» := []
  for «m» in «moves» do
    let mut «n» := «m»
    «n» := { «n» with «found» := false }
    «out» := («out» ++ [«n»])
  return «out»

def «window_start» («day» : Int) : Except String (Int) := do
  return (← chk («day» - (29 : Int)))

def «find_move» («moves» : List (Moved)) («e» : Entry) («index» : Int) («start» : Int) : Except String ((Unit × List (Moved) × Entry)) := do
  let mut «moves» := «moves»
  let mut «e» := «e»
  let mut «out» := []
  for «m» in «moves» do
    let mut «n» := «m»
    if (((((!(«e»).«moved») && (!(«m»).«found»)) && (decide ((«m»).«amount» = («e»).«amount»))) && (decide ((«m»).«day» ≥ «start»))) && ((decide ((«e»).«day» > («m»).«day»)) || ((decide ((«e»).«day» = («m»).«day»)) && (decide («index» ≥ («m»).«after»))))) then
      «e» := { «e» with «moved» := true }
      «n» := ({ «amount» := («m»).«amount», «day» := («e»).«day», «after» := «index», «found» := true } : Moved)
    «out» := («out» ++ [«n»])
  «moves» := «out»
  return ((), «moves», «e»)

def «count_on» («entries» : List (Entry)) («day» : Int) : Except String (Int) := do
  let mut «n» := (0 : Int)
  for «e» in «entries» do
    if (decide ((«e»).«day» = «day»)) then
      «n» := (← chk («n» + (1 : Int)))
  return «n»

def «insert» («entries» : List (Entry)) («new» : Entry) : Except String (List (Entry)) := do
  let mut «out» := []
  let mut «placed» := false
  for «e» in «entries» do
    if ((!«placed») && (decide ((«e»).«day» > («new»).«day»))) then
      «out» := («out» ++ [«new»])
      «placed» := true
    «out» := («out» ++ [«e»])
  if (!«placed») then
    «out» := («out» ++ [«new»])
  return «out»

def «read_history» («old» : Ledger) («reply» : BankReply) : Except String (Ledger) := do
  if (!(«reply»).«ok») then
    return (← «blank» «old» Status.Failed)
  if ((decide ((«reply»).«today» < (0 : Int))) || (!(← «believable» («reply»).«opening»))) then
    return (← «blank» «old» Status.Failed)
  let mut «l» := (← «blank» «old» Status.Ready)
  «l» := { «l» with «today» := («reply»).«today» }
  «l» := { «l» with «version» := («reply»).«version» }
  «l» := { «l» with «opening» := («reply»).«opening» }
  «l» := { «l» with «moves» := (← «none_found» («old»).«moves») }
  let mut «start» := (← «window_start» («reply»).«today»)
  for «t» in («reply»).«txns» do
    if (((!(← «believable» («t»).«amount»)) || (decide ((«t»).«day» < (max (0 : Int) «start»)))) || (decide ((«t»).«day» > («reply»).«today»))) then
      return (← «blank» «old» Status.Failed)
    let mut «e» := ({ «day» := («t»).«day», «amount» := («t»).«amount», «moved» := false } : Entry)
    let (_, out10_0, out10_1) ← «find_move» («l»).«moves» «e» (← «count_on» («l»).«entries» («t»).«day») «start»
    «l» := { «l» with «moves» := out10_0 }
    «e» := out10_1
    «l» := { «l» with «entries» := (← «insert» («l»).«entries» «e») }
    «l» := { «l» with «seen» := (← chk ((«l»).«seen» + (1 : Int))) }
  let mut «total» := («l»).«opening»
  for «x» in («l»).«entries» do
    «total» := (← chk («total» + («x»).«amount»))
    if (!(← «believable» «total»)) then
      return (← «blank» «old» Status.Failed)
  if (decide («total» < (0 : Int))) then
    return (← «blank» «old» Status.Failed)
  return «l»

def «today» («st» : State) : Except String (Int) := do
  return (max ((«st»).«checking»).«today» ((«st»).«savings»).«today»)

def «record_move» («st» : State) («a» : Account) («day» : Int) («amount» : Int) : Except String ((Unit × State)) := do
  let mut «st» := «st»
  let mut «l» := (← «ledger» «st» «a»)
  «l» := { «l» with «moves» := ((«l»).«moves» ++ [({ «amount» := «amount», «day» := «day», «after» := (← «count_on» («l»).«entries» «day»), «found» := false } : Moved)]) }
  «l» := { «l» with «entries» := ((«l»).«entries» ++ [({ «day» := «day», «amount» := «amount», «moved» := true } : Entry)]) }
  let (_, out3_0) ← «set_ledger» «st» «a» «l»
  «st» := out3_0
  return ((), «st»)

def «on_bank» («st» : State) («req» : BankRequest) («reply» : BankReply) («ctx» : Ctx) : Except String ((State × Ctx)) := do
  let mut «ctx» := «ctx»
  let mut «next» := «st»
  if (decide ((«req»).«kind» ≠ Kind.Transfer)) then
    let mut «old» := (← «ledger» «st» («req»).«account»)
    if ((decide ((«old»).«status» = Status.Ready)) && ((decide ((«st»).«stage» = Stage.Sending)) || (!(«reply»).«ok»))) then
      «old» := { «old» with «feed» := Feed.Stopped }
      if («reply»).«ok» then
        «old» := { «old» with «status» := Status.Loading }
      let (_, out4_0) ← «set_ledger» «next» («req»).«account» «old»
      «next» := out4_0
      return («next», «ctx»)
    let mut «l» := (← «read_history» «old» «reply»)
    let (_, out4_0) ← «set_ledger» «next» («req»).«account» «l»
    «next» := out4_0
    if (decide ((«l»).«status» = Status.Ready)) then
      «ctx» := { «ctx» with «bank» := («ctx»).«bank» ++ [(← «watch» («req»).«account» («l»).«version»)] }
    return («next», «ctx»)
  if (!(«reply»).«ok») then
    «next» := { «next» with «stage» := Stage.Refused }
    let (_, out3_0, out3_1) ← «resume» «next» «ctx»
    «next» := out3_0
    «ctx» := out3_1
    return («next», «ctx»)
  let mut «day» := (← «today» «st»)
  let (_, out4_0) ← «record_move» «next» («req»).«account» «day» (← chk ((0 : Int) - («req»).«amount»))
  «next» := out4_0
  let (_, out5_0) ← «record_move» «next» («req»).«to» «day» («req»).«amount»
  «next» := out5_0
  «next» := { «next» with «stage» := Stage.Done }
  let (_, out7_0, out7_1) ← «resume» «next» «ctx»
  «next» := out7_0
  «ctx» := out7_1
  return («next», «ctx»)

def «stopped» («l» : Ledger) : Except String (Bool) := do
  return ((decide ((«l»).«status» = Status.Ready)) && (decide ((«l»).«feed» = Feed.Stopped)))

def «out_of_date» («st» : State) : Except String (Bool) := do
  return ((decide ((«st»).«stage» ≠ Stage.Sending)) && ((← «stopped» («st»).«checking») || (← «stopped» («st»).«savings»)))

def «any_broken» («st» : State) : Except String (Bool) := do
  return ((← «broken» («st»).«checking») || (← «broken» («st»).«savings»))

def «as_of» («l» : Ledger) («day» : Int) : Except String (Ledger) := do
  let mut «out» := «l»
  «out» := { «out» with «today» := «day» }
  «out» := { «out» with «entries» := [] }
  for «e» in («l»).«entries» do
    if (decide ((«e»).«day» < (← «window_start» «day»))) then
      «out» := { «out» with «opening» := (← chk ((«out»).«opening» + («e»).«amount»)) }
    else
      «out» := { «out» with «entries» := ((«out»).«entries» ++ [«e»]) }
  return «out»

def «recent» («st» : State) («a» : Account) : Except String (Ledger) := do
  return (← «as_of» (← «ledger» «st» «a») (← «today» «st»))

def «combined» («st» : State) : Except String (Ledger) := do
  let mut «l» := (← «recent» «st» Account.Checking)
  let mut «s» := (← «recent» «st» Account.Savings)
  «l» := { «l» with «opening» := (← chk ((«l»).«opening» + («s»).«opening»)) }
  for «e» in («s»).«entries» do
    «l» := { «l» with «entries» := (← «insert» («l»).«entries» «e») }
  return «l»

def «text_width» («s» : String) : Except String (Int) := do
  return (← chk ((← chk ((4 : Int) * ((«s»).length : Int))) - (1 : Int)))

def «centered_in» («x» : Int) («w» : Int) («y» : Int) («s» : String) («c» : Color) : Except String (Item Msg) := do
  return (Item.text (← chk («x» + (← sdiv (← chk («w» - (← «text_width» «s»))) (2 : Int)))) «y» «s» «c»)

def «centered» («y» : Int) («s» : String) («c» : Color) : Except String (Item Msg) := do
  return (← «centered_in» (0 : Int) (96 : Int) «y» «s» «c»)

def «rounded» («x» : Int) («y» : Int) («w» : Int) («h» : Int) («label» : String) («fill» : Color) («ink» : Color) («m» : Msg) : Except String (List (Item Msg)) := do
  return [(Item.button «x» «y» «w» «h» «label» «fill» «ink» «m»), (Item.rect «x» «y» (2 : Int) (1 : Int) Color.white), (Item.rect «x» (← chk («y» + (1 : Int))) (1 : Int) (1 : Int) Color.white), (Item.rect (← chk ((← chk («x» + «w»)) - (2 : Int))) «y» (2 : Int) (1 : Int) Color.white), (Item.rect (← chk ((← chk («x» + «w»)) - (1 : Int))) (← chk («y» + (1 : Int))) (1 : Int) (1 : Int) Color.white), (Item.rect «x» (← chk ((← chk («y» + «h»)) - (1 : Int))) (2 : Int) (1 : Int) Color.white), (Item.rect «x» (← chk ((← chk («y» + «h»)) - (2 : Int))) (1 : Int) (1 : Int) Color.white), (Item.rect (← chk ((← chk («x» + «w»)) - (2 : Int))) (← chk ((← chk («y» + «h»)) - (1 : Int))) (2 : Int) (1 : Int) Color.white), (Item.rect (← chk ((← chk («x» + «w»)) - (1 : Int))) (← chk ((← chk («y» + «h»)) - (2 : Int))) (1 : Int) (1 : Int) Color.white)]

def «pad3» («n» : Int) : Except String (String) := do
  if (decide («n» < (10 : Int))) then
    return ("00" ++ (toString «n»))
  if (decide («n» < (100 : Int))) then
    return ("0" ++ (toString «n»))
  return (toString «n»)

def «commas».go (fuel : Nat) («n» : Int) : Except String (String) :=
  match fuel with
  | 0 => throw "commas: out of fuel"
  | fuel + 1 => do
    if (decide («n» < (1000 : Int))) then
      return (toString «n»)
    return (((← «commas».go fuel (← sdiv «n» (1000 : Int))) ++ ",") ++ (← «pad3» (← smod «n» (1000 : Int))))

def «commas» («n» : Int) : Except String (String) := «commas».go 1000 «n»

def «dollars» («n» : Int) : Except String (String) := do
  if (decide («n» < (0 : Int))) then
    return ("-$" ++ (← «commas» (← chk ((0 : Int) - «n»))))
  return ("$" ++ (← «commas» «n»))

def «move_bar» («st» : State) : Except String (List (Item Msg)) := do
  if (decide ((«st»).«stage» = Stage.Sending)) then
    return (← «rounded» (3 : Int) (2 : Int) (90 : Int) (13 : Int) (("MOVING " ++ (← «dollars» («st»).«amount»)) ++ "...") Color.black Color.white Msg.OpenMove)
  if (decide ((«st»).«stage» = Stage.Done)) then
    return (← «rounded» (3 : Int) (2 : Int) (90 : Int) (13 : Int) ("MOVED " ++ (← «dollars» («st»).«amount»)) Color.green Color.black Msg.OpenMove)
  if (decide ((«st»).«stage» = Stage.Refused)) then
    return (← «rounded» (3 : Int) (2 : Int) (90 : Int) (13 : Int) "MOVE FAILED" Color.red Color.white Msg.OpenMove)
  if (← «both_ready» «st») then
    return (← «rounded» (3 : Int) (2 : Int) (90 : Int) (13 : Int) "MOVE MONEY" Color.blue Color.white Msg.OpenMove)
  return [(← «centered» (6 : Int) "TO MOVE MONEY LOAD BOTH" Color.black)]

def «load_failed» («st» : State) : Except String (List (Item Msg)) := do
  let mut «items» := ([(← «centered» (152 : Int) "MY BANK" Color.black), (← «centered» (92 : Int) "FAILED TO LOAD ACCOUNT" Color.black)] ++ (← «rounded» (18 : Int) (68 : Int) (60 : Int) (15 : Int) "TRY AGAIN" Color.blue Color.white Msg.Retry))
  if (decide ((«st»).«stage» ≠ Stage.Choosing)) then
    return («items» ++ (← «move_bar» «st»))
  return «items»

def «account_name» («a» : Account) : Except String (String) := do
  if (decide («a» = Account.Checking)) then
    return "CHECKING"
  return "SAVINGS"

def «right_text» («right» : Int) («y» : Int) («s» : String) («c» : Color) : Except String (Item Msg) := do
  return (Item.text (← chk («right» - (← «text_width» «s»))) «y» «s» «c»)

def «balance_text» («l» : Ledger) : Except String (String) := do
  if (decide ((«l»).«status» = Status.Ready)) then
    return (← «dollars» (← «balance» «l»))
  if (decide ((«l»).«status» = Status.Loading)) then
    return "LOADING"
  return "UNKNOWN"

def «holds» («y» : Int) («st» : State) («a» : Account) : Except String (List (Item Msg)) := do
  return [(Item.text (3 : Int) «y» (← «account_name» «a») Color.black), (← «right_text» (93 : Int) «y» (← «balance_text» (← «ledger» «st» «a»)) Color.black)]

def «confirmation» («st» : State) : Except String (List (Item Msg)) := do
  let mut «title» := "BALANCES NOW"
  if (← «out_of_date» «st») then
    «title» := "LAST KNOWN BALANCES"
  return ((([(← «centered» (152 : Int) "MOVE MONEY" Color.black), (← «centered» (132 : Int) ("MOVED " ++ (← «dollars» («st»).«amount»)) Color.black), (← «centered» (123 : Int) ("FROM " ++ (← «account_name» («st»).«from»)) Color.black), (← «centered» (114 : Int) ("TO " ++ (← «account_name» (← «other» («st»).«from»))) Color.black), (← «centered» (92 : Int) «title» Color.black)] ++ (← «rounded» (3 : Int) (3 : Int) (90 : Int) (13 : Int) "DONE" Color.blue Color.white Msg.Finish)) ++ (← «holds» (81 : Int) «st» Account.Checking)) ++ (← «holds» (72 : Int) «st» Account.Savings))

def «outlined» («x» : Int) («y» : Int) («w» : Int) («h» : Int) («label» : String) («m» : Msg) : Except String (List (Item Msg)) := do
  return ((← «rounded» «x» «y» «w» «h» "" Color.black Color.black «m») ++ [(Item.button (← chk («x» + (1 : Int))) (← chk («y» + (1 : Int))) (← chk («w» - (2 : Int))) (← chk («h» - (2 : Int))) «label» Color.white Color.black «m»), (Item.rect (← chk («x» + (1 : Int))) (← chk («y» + (1 : Int))) (1 : Int) (1 : Int) Color.black), (Item.rect (← chk ((← chk («x» + «w»)) - (2 : Int))) (← chk («y» + (1 : Int))) (1 : Int) (1 : Int) Color.black), (Item.rect (← chk («x» + (1 : Int))) (← chk ((← chk («y» + «h»)) - (2 : Int))) (1 : Int) (1 : Int) Color.black), (Item.rect (← chk ((← chk («x» + «w»)) - (2 : Int))) (← chk ((← chk («y» + «h»)) - (2 : Int))) (1 : Int) (1 : Int) Color.black)])

def «right_arrow» («x» : Int) («y» : Int) («w» : Int) («c» : Color) : Except String (List (Item Msg)) := do
  return [(Item.rect «x» «y» «w» (1 : Int) «c»), (Item.rect (← chk ((← chk («x» + «w»)) - (2 : Int))) (← chk («y» - (1 : Int))) (1 : Int) (3 : Int) «c»), (Item.rect (← chk ((← chk («x» + «w»)) - (3 : Int))) (← chk («y» - (2 : Int))) (1 : Int) (5 : Int) «c»)]

def «route» («x» : Int) («st» : State) : Except String (List (Item Msg)) := do
  let mut «source» := (← «account_name» («st»).«from»)
  let mut «arrow_x» := (← chk ((← chk («x» + (← «text_width» «source»))) + (3 : Int)))
  return ([(Item.text «x» (133 : Int) «source» Color.black), (Item.text (← chk («arrow_x» + (10 : Int))) (133 : Int) (← «account_name» (← «other» («st»).«from»)) Color.black)] ++ (← «right_arrow» «arrow_x» (135 : Int) (7 : Int) Color.black))

def «left_arrow» («x» : Int) («y» : Int) («w» : Int) («c» : Color) : Except String (List (Item Msg)) := do
  return [(Item.rect «x» «y» «w» (1 : Int) «c»), (Item.rect (← chk («x» + (1 : Int))) (← chk («y» - (1 : Int))) (1 : Int) (3 : Int) «c»), (Item.rect (← chk («x» + (2 : Int))) (← chk («y» - (2 : Int))) (1 : Int) (5 : Int) «c»)]

def «swap_button» («x» : Int) («y» : Int) : Except String (List (Item Msg)) := do
  return (((← «rounded» «x» «y» (15 : Int) (17 : Int) "" Color.blue Color.white Msg.Swap) ++ (← «right_arrow» (← chk («x» + (3 : Int))) (← chk («y» + (11 : Int))) (9 : Int) Color.white)) ++ (← «left_arrow» (← chk («x» + (3 : Int))) (← chk («y» + (5 : Int))) (9 : Int) Color.white))

def «choosing» («st» : State) : Except String (List (Item Msg)) := do
  let mut «cancel» := (← «outlined» (3 : Int) (3 : Int) (90 : Int) (13 : Int) "CANCEL" Msg.Finish)
  if (!(← «both_ready» «st»)) then
    return («cancel» ++ [(← «centered» (84 : Int) "LOADING..." Color.black)])
  let mut «items» := (((← «route» (3 : Int) «st») ++ (← «swap_button» (78 : Int) (127 : Int))) ++ «cancel»)
  if (← «out_of_date» «st») then
    «items» := («items» ++ [(← «centered» (99 : Int) "BALANCES OUT OF DATE" Color.red)])
  if (decide ((← «most_movable» «st») = (0 : Int))) then
    return («items» ++ [(← «centered» (84 : Int) ((← «account_name» («st»).«from») ++ " IS EMPTY") Color.red)])
  «items» := (((((((«items» ++ [(← «centered» (92 : Int) "HOW MUCH?" Color.black), (← «centered» (83 : Int) (← «dollars» («st»).«amount») Color.black)]) ++ (← «rounded» (3 : Int) (63 : Int) (28 : Int) (13 : Int) "+1" Color.blue Color.white Msg.Add1)) ++ (← «rounded» (34 : Int) (63 : Int) (28 : Int) (13 : Int) "+10" Color.blue Color.white Msg.Add10)) ++ (← «rounded» (65 : Int) (63 : Int) (28 : Int) (13 : Int) "+100" Color.blue Color.white Msg.Add100)) ++ (← «rounded» (3 : Int) (47 : Int) (28 : Int) (13 : Int) "+1000" Color.blue Color.white Msg.Add1000)) ++ (← «outlined» (34 : Int) (47 : Int) (28 : Int) (13 : Int) "ALL" Msg.All)) ++ (← «outlined» (65 : Int) (47 : Int) (28 : Int) (13 : Int) "CLEAR" Msg.Clear))
  if (← «can_send» «st») then
    return («items» ++ (← «rounded» (3 : Int) (21 : Int) (90 : Int) (13 : Int) ("MOVE " ++ (← «dollars» («st»).«amount»)) Color.green Color.black Msg.Send))
  if (decide ((«st»).«amount» > (← «most_movable» «st»))) then
    return («items» ++ [(← «centered» (25 : Int) ((← «account_name» («st»).«from») ++ " HOLDS LESS") Color.red)])
  return «items»

def «move_page» («st» : State) : Except String (List (Item Msg)) := do
  if (decide ((«st»).«stage» = Stage.Done)) then
    return (← «confirmation» «st»)
  let mut «items» := (([(← «centered» (152 : Int) "MOVE MONEY" Color.black)] ++ (← «holds» (116 : Int) «st» Account.Checking)) ++ (← «holds» (107 : Int) «st» Account.Savings))
  if (decide ((«st»).«stage» = Stage.Choosing)) then
    return («items» ++ (← «choosing» «st»))
  «items» := ((«items» ++ (← «route» (12 : Int) «st»)) ++ [(← «centered» (84 : Int) (← «dollars» («st»).«amount») Color.black)])
  if (decide ((«st»).«stage» = Stage.Sending)) then
    return ((«items» ++ [(← «centered» (94 : Int) "MOVING..." Color.black)]) ++ (← «outlined» (3 : Int) (3 : Int) (90 : Int) (13 : Int) "HOME" Msg.GoHome))
  return (((«items» ++ [(← «centered» (94 : Int) "THE BANK DID NOT MOVE" Color.red)]) ++ (← «rounded» (3 : Int) (21 : Int) (90 : Int) (13 : Int) "TRY AGAIN" Color.blue Color.white Msg.Again)) ++ (← «outlined» (3 : Int) (3 : Int) (90 : Int) (13 : Int) "CANCEL" Msg.Finish))

def «heading» («st» : State) : Except String (List (Item Msg)) := do
  if (← «out_of_date» «st») then
    return (← «rounded» (8 : Int) (150 : Int) (80 : Int) (9 : Int) "OUT OF DATE. RETRY" Color.red Color.white Msg.Retry)
  return [(← «centered» (152 : Int) "MY BANK" Color.black)]

def «points» («l» : Ledger) : Except String (List (Point)) := do
  let mut «out» := []
  let mut «day» := (← «window_start» («l»).«today»)
  let mut «total» := («l»).«opening»
  for «e» in («l»).«entries» do
    if (decide ((«e»).«day» > «day»)) then
      «out» := («out» ++ [({ «day» := «day», «balance» := «total» } : Point)])
    «day» := («e»).«day»
    «total» := (← chk («total» + («e»).«amount»))
  return («out» ++ [({ «day» := «day», «balance» := «total» } : Point)])

def «graph_height» : Except String (Int) := do
  return (25 : Int)

def «day_x» («day» : Int) («start» : Int) : Except String (Int) := do
  return (← chk ((3 : Int) + (← chk ((← chk («day» - «start»)) * (3 : Int)))))

def «bar» («p» : Point) («until» : Int) («start» : Int) («zero» : Int) («range» : Int) : Except String (Item Msg) := do
  let mut «x» := (← «day_x» («p»).«day» «start»)
  let mut «w» := (← chk ((← «day_x» «until» «start») - «x»))
  let mut «h» := (← sdiv (← chk ((← chk (if («p»).«balance» < 0 then -(«p»).«balance» else («p»).«balance»)) * (← «graph_height»))) «range»)
  if (decide ((«p»).«balance» < (0 : Int))) then
    return (Item.rect «x» (← chk («zero» - «h»)) «w» «h» Color.red)
  return (Item.rect «x» (← chk («zero» + (1 : Int))) «w» «h» Color.blue)

def «graph» («l» : Ledger) : Except String (List (Item Msg)) := do
  let mut «ps» := (← «points» «l»)
  let mut «high» := ((← atE «ps» (0 : Int))).«balance»
  let mut «top» := (0 : Int)
  let mut «bottom» := (0 : Int)
  for «p» in «ps» do
    «high» := (max «high» («p»).«balance»)
    «top» := (max «top» («p»).«balance»)
    «bottom» := (min «bottom» («p»).«balance»)
  let mut «range» := (max (1 : Int) (← chk («top» - «bottom»)))
  let mut «zero» := (← chk ((107 : Int) + (← sdiv (← chk ((← chk ((0 : Int) - «bottom»)) * (← «graph_height»))) «range»)))
  let mut «items» := [(Item.text (3 : Int) (135 : Int) "HIGHEST" Color.black), (← «right_text» (93 : Int) (135 : Int) (← «dollars» «high») Color.black)]
  let mut «start» := (← «window_start» («l»).«today»)
  let mut «prev» := (← atE «ps» (0 : Int))
  for «q» in «ps» do
    if (decide ((«q»).«day» > («prev»).«day»)) then
      «items» := («items» ++ [(← «bar» «prev» («q»).«day» «start» «zero» «range»)])
    «prev» := «q»
  return («items» ++ [(← «bar» «prev» (← chk ((«l»).«today» + (1 : Int))) «start» «zero» «range»), (Item.rect (3 : Int) «zero» (90 : Int) (1 : Int) Color.black), (Item.text (3 : Int) (99 : Int) "29 DAYS AGO" Color.black), (← «right_text» (93 : Int) (99 : Int) "TODAY" Color.black)])

def «overview» («st» : State) : Except String (List (Item Msg)) := do
  if (!(← «both_ready» «st»)) then
    return [(← «centered» (120 : Int) "LOADING..." Color.black)]
  let mut «l» := (← «combined» «st»)
  let mut «items» := [(Item.text (3 : Int) (143 : Int) "TOTAL" Color.black), (← «right_text» (93 : Int) (143 : Int) (← «dollars» (← «balance» «l»)) Color.black)]
  if ((decide ((((«l»).«entries»).length : Int) = (0 : Int))) && (decide ((«l»).«opening» = (0 : Int)))) then
    return («items» ++ [(← «centered» (120 : Int) "NOTHING TO GRAPH YET" Color.black)])
  return («items» ++ (← «graph» «l»))

def «account_card» («x» : Int) («st» : State) («a» : Account) («m» : Msg) : Except String (List (Item Msg)) := do
  let mut «l» := (← «ledger» «st» «a»)
  let mut «ink» := Color.black
  let mut «items» := []
  if (decide ((«st»).«shown» = «a»)) then
    «ink» := Color.white
    «items» := (← «rounded» «x» (73 : Int) (45 : Int) (22 : Int) "" Color.blue Color.white «m»)
  else
    «items» := (← «outlined» «x» (73 : Int) (45 : Int) (22 : Int) "" «m»)
  return («items» ++ [(← «centered_in» «x» (45 : Int) (86 : Int) (← «account_name» «a») «ink»), (← «centered_in» «x» (45 : Int) (77 : Int) (← «balance_text» «l») «ink»)])

def «newest_first» («entries» : List (Entry)) : Except String (List (Entry)) := do
  let mut «out» := []
  for «e» in «entries» do
    «out» := ([«e»] ++ «out»)
  return «out»

def «days_ago» («day» : Int) («now» : Int) : Except String (String) := do
  if (decide («day» = «now»)) then
    return "TODAY"
  return ((toString (← chk («now» - «day»))) ++ "D AGO")

def «entry_row» («y» : Int) («e» : Entry) («now» : Int) : Except String (List (Item Msg)) := do
  let mut «items» := [(Item.text (3 : Int) «y» (← «days_ago» («e»).«day» «now») Color.black)]
  if («e»).«moved» then
    «items» := («items» ++ [(Item.text (33 : Int) «y» "MOVE" Color.blue)])
  if (decide ((«e»).«amount» < (0 : Int))) then
    return («items» ++ [(← «right_text» (93 : Int) «y» (← «dollars» («e»).«amount») Color.red)])
  return («items» ++ [(← «right_text» (93 : Int) «y» ("+" ++ (← «dollars» («e»).«amount»)) Color.black)])

def «transactions» («l» : Ledger) : Except String (List (Item Msg)) := do
  let mut «title» := "LATEST TRANSACTIONS"
  if (decide ((((«l»).«entries»).length : Int) > (5 : Int))) then
    «title» := ("LATEST 5 OF " ++ (toString (((«l»).«entries»).length : Int)))
  let mut «items» := [(Item.text (3 : Int) (63 : Int) «title» Color.black)]
  let mut «y» := (54 : Int)
  for «e» in (← «newest_first» («l»).«entries») do
    if (decide («y» ≥ (26 : Int))) then
      «items» := («items» ++ (← «entry_row» «y» «e» («l»).«today»))
    «y» := (← chk («y» - (7 : Int)))
  return «items»

def «details» («l» : Ledger) : Except String (List (Item Msg)) := do
  if (decide ((«l»).«status» = Status.Loading)) then
    return [(← «centered» (45 : Int) "LOADING..." Color.black)]
  if (decide ((((«l»).«entries»).length : Int) = (0 : Int))) then
    return [(← «centered» (49 : Int) "NO TRANSACTIONS" Color.black), (← «centered» (40 : Int) "IN THE LAST 30 DAYS" Color.black)]
  return (← «transactions» «l»)

def «view» («st» : State) : Except String (List (Item Msg)) := do
  if ((← «any_broken» «st») && ((decide ((«st»).«page» = Page.Home)) || (decide ((«st»).«stage» = Stage.Choosing)))) then
    return (← «load_failed» «st»)
  if (decide ((«st»).«page» = Page.Move)) then
    return (← «move_page» «st»)
  return ((((((← «heading» «st») ++ (← «overview» «st»)) ++ (← «account_card» (2 : Int) «st» Account.Checking Msg.ShowChecking)) ++ (← «account_card» (49 : Int) «st» Account.Savings Msg.ShowSavings)) ++ (← «details» (← «recent» «st» («st»).«shown»))) ++ (← «move_bar» «st»))

def «txn» («day» : Int) («amount» : Int) : Except String (Txn) := do
  return ({ «day» := «day», «amount» := «amount» } : Txn)

def «failed_reply» : Except String (BankReply) := do
  return ({ «ok» := false, «version» := (0 : Int), «today» := (0 : Int), «opening» := (0 : Int), «txns» := [] } : BankReply)

def «history_reply» («version» : Int) («today» : Int) («opening» : Int) («txns» : List (Txn)) : Except String (BankReply) := do
  return ({ «ok» := true, «version» := «version», «today» := «today», «opening» := «opening», «txns» := «txns» } : BankReply)

def «bank_allows» («req» : BankRequest) («reply» : BankReply) : Except String (Bool) := do
  if ((!(«reply»).«ok») || (decide ((«req»).«kind» = Kind.Transfer))) then
    return (decide ((((«reply»).«txns»).length : Int) = (0 : Int)))
  return true

def «bank_replies» («req» : BankRequest) : Except String (List (BankReply)) := do
  if (decide ((«req»).«kind» = Kind.Transfer)) then
    return [(← «history_reply» (0 : Int) (0 : Int) (0 : Int) []), (← «failed_reply»)]
  let mut «v» := (← chk ((«req»).«since» + (1 : Int)))
  return [(← «history_reply» «v» (40 : Int) (500 : Int) [(← «txn» (12 : Int) (1000 : Int)), (← «txn» (15 : Int) (← chk (-(40 : Int)))), (← «txn» (20 : Int) (← chk (-(25 : Int)))), (← «txn» (31 : Int) (600 : Int))]), (← «failed_reply»), (← «history_reply» «v» (40 : Int) (0 : Int) []), (← «history_reply» «v» (40 : Int) (500 : Int) [(← «txn» (12 : Int) (1000 : Int)), (← «txn» (15 : Int) (← chk (-(40 : Int)))), (← «txn» (15 : Int) (← chk (-(40 : Int))))]), (← «history_reply» «v» (40 : Int) (500 : Int) [(← «txn» (20 : Int) (← chk (-(25 : Int)))), (← «txn» (12 : Int) (1000 : Int)), (← «txn» (15 : Int) (← chk (-(40 : Int))))]), (← «history_reply» «v» (40 : Int) (500 : Int) [(← «txn» (2 : Int) (1000 : Int)), (← «txn» (55 : Int) (← chk (-(999 : Int))))]), (← «history_reply» «v» (40 : Int) (100 : Int) [(← «txn» (30 : Int) (← chk (-(60 : Int)))), (← «txn» (33 : Int) (← chk (-(75 : Int))))]), (← «history_reply» «v» (40 : Int) (2000000000 : Int) [(← «txn» (20 : Int) (2000000000 : Int))])]

def «bank_start» : Except String (BankServer) := do
  return ({ «day» := (45 : Int), «version» := (1 : Int), «checking» := [(← «txn» (1 : Int) (800 : Int)), (← «txn» (14 : Int) (900 : Int)), (← «txn» (18 : Int) (← chk (-(40 : Int)))), (← «txn» (21 : Int) (← chk (-(12 : Int)))), (← «txn» (28 : Int) (900 : Int)), (← «txn» (30 : Int) (← chk (-(60 : Int)))), (← «txn» (33 : Int) (25 : Int)), (← «txn» (35 : Int) (← chk (-(230 : Int)))), (← «txn» (39 : Int) (← chk (-(15 : Int)))), (← «txn» (42 : Int) (900 : Int)), (← «txn» (44 : Int) (← chk (-(45 : Int))))], «savings» := [(← «txn» (1 : Int) (5000 : Int)), (← «txn» (31 : Int) (12 : Int))] } : BankServer)

def «history» («srv» : BankServer) («a» : Account) : Except String (List (Txn)) := do
  if (decide («a» = Account.Savings)) then
    return («srv»).«savings»
  return («srv»).«checking»

def «total» («txns» : List (Txn)) : Except String (Int) := do
  let mut «sum» := (0 : Int)
  for «t» in «txns» do
    «sum» := (← chk («sum» + («t»).«amount»))
  return «sum»

def «window» («srv» : BankServer) («txns» : List (Txn)) : Except String (BankReply) := do
  let mut «opening» := (0 : Int)
  let mut «recent» := []
  for «t» in «txns» do
    if (decide ((«t»).«day» > (← chk ((«srv»).«day» - (30 : Int))))) then
      «recent» := («recent» ++ [«t»])
    else
      «opening» := (← chk («opening» + («t»).«amount»))
  return (← «history_reply» («srv»).«version» («srv»).«day» «opening» «recent»)

def «answer» («srv» : BankServer) («reply» : BankReply) : Except String (BankStep) := do
  return ({ «server» := «srv», «answered» := true, «reply» := «reply» } : BankStep)

def «bank_handle» («srv» : BankServer) («req» : BankRequest) : Except String (BankStep) := do
  if (decide ((«req»).«kind» = Kind.Transfer)) then
    if (((decide ((«req»).«amount» ≤ (0 : Int))) || (decide ((«req»).«account» = («req»).«to»))) || (decide ((«req»).«amount» > (← «total» (← «history» «srv» («req»).«account»))))) then
      return (← «answer» «srv» (← «failed_reply»))
    let mut «next» := «srv»
    «next» := { «next» with «version» := (← chk ((«srv»).«version» + (1 : Int))) }
    let mut «out» := [(← «txn» («srv»).«day» (← chk ((0 : Int) - («req»).«amount»)))]
    let mut «into» := [(← «txn» («srv»).«day» («req»).«amount»)]
    if (decide ((«req»).«account» = Account.Checking)) then
      «next» := { «next» with «checking» := ((«srv»).«checking» ++ «out») }
      «next» := { «next» with «savings» := ((«srv»).«savings» ++ «into») }
    else
      «next» := { «next» with «savings» := ((«srv»).«savings» ++ «out») }
      «next» := { «next» with «checking» := ((«srv»).«checking» ++ «into») }
    return (← «answer» «next» (← «history_reply» («next»).«version» («next»).«day» (0 : Int) []))
  if ((decide ((«req»).«kind» = Kind.Watch)) && (decide ((«srv»).«version» ≤ («req»).«since»))) then
    return ({ «server» := «srv», «answered» := false, «reply» := (← «failed_reply») } : BankStep)
  return (← «answer» «srv» (← «window» «srv» (← «history» «srv» («req»).«account»)))

def «bank_tick» («srv» : BankServer) : Except String (BankServer) := do
  let mut «next» := «srv»
  «next» := { «next» with «day» := (← chk ((«srv»).«day» + (1 : Int))) }
  let mut «r» := (← smod (← chk ((«next»).«day» * (37 : Int))) (100 : Int))
  let mut «amount» := (← chk ((0 : Int) - (← chk ((← smod «r» (60 : Int)) + (3 : Int)))))
  if (decide ((← smod («next»).«day» (14 : Int)) = (0 : Int))) then
    «amount» := (900 : Int)
  else
    if (decide («r» < (30 : Int))) then
      «amount» := (← chk («r» + (10 : Int)))
  if (decide ((← chk ((← «total» («srv»).«checking») + «amount»)) ≥ (0 : Int))) then
    «next» := { «next» with «checking» := ((«srv»).«checking» ++ [(← «txn» («next»).«day» «amount»)]) }
    «next» := { «next» with «version» := (← chk ((«srv»).«version» + (1 : Int))) }
  return «next»

/-- The app, for the platform's semantics (`Sprout.Model`). -/
def model : Model State Msg BankRequest BankReply where
  server := "bank"
  init := do
    let (st, ctx) ← «init» ⟨[]⟩
    pure (st, ctx.«bank»)
  view := «view»
  update st m := do
    let (st, ctx) ← «update» st m ⟨[]⟩
    pure (st, ctx.«bank»)
  reply st r a := do
    let (st, ctx) ← «on_bank» st r a ⟨[]⟩
    pure (st, ctx.«bank»)
  allows := «bank_allows»
  msg := Msg.toValue
  req := BankRequest.toValue
  rep := BankReply.toValue

end Bank
