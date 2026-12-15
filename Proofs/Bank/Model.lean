-- Generated from .sprout source by Sprout.Emit. Do not edit.
import Sprout.Clean

namespace Proofs.Bank
open Sprout Sprout.Clean

inductive Page where
  | Home
  | Confirm
  deriving DecidableEq, Repr

inductive Msg where
  | Pay
  | Ok
  | Cancel
  | Minus
  | Plus
  | Undo
  deriving DecidableEq, Repr

structure State where
  «balance» : Int
  «page» : Page
  «amount» : Int
  «last» : Int
  «nofunds» : Bool
  deriving DecidableEq, Repr

def «init» : Except String (State) := do
  return ({ «balance» := 1234, «page» := Page.Home, «amount» := 25, «last» := 0, «nofunds» := false } : State)

def «update» («st» : State) («m» : Msg) : Except String (State) := do
  let mut «next» := «st»
  if (decide («m» = Msg.Pay)) then
    «next» := { «next» with «page» := Page.Confirm }
    «next» := { «next» with «amount» := 25 }
    «next» := { «next» with «nofunds» := false }
  else
    if (decide («m» = Msg.Ok)) then
      if (decide ((«st»).«amount» > («st»).«balance»)) then
        «next» := { «next» with «nofunds» := true }
      else
        «next» := { «next» with «balance» := (← chk ((«st»).«balance» - («st»).«amount»)) }
        «next» := { «next» with «last» := («st»).«amount» }
        «next» := { «next» with «page» := Page.Home }
        «next» := { «next» with «nofunds» := false }
    else
      if (decide («m» = Msg.Minus)) then
        if (decide ((«st»).«amount» > 5)) then
          «next» := { «next» with «amount» := (← chk ((«st»).«amount» - 5)) }
      else
        if (decide («m» = Msg.Plus)) then
          if (decide ((«st»).«amount» < 100)) then
            «next» := { «next» with «amount» := (← chk ((«st»).«amount» + 5)) }
        else
          if (decide («m» = Msg.Undo)) then
            «next» := { «next» with «balance» := (← chk ((«st»).«balance» + («st»).«last»)) }
            «next» := { «next» with «last» := 0 }
          else
            «next» := { «next» with «page» := Page.Home }
            «next» := { «next» with «nofunds» := false }
  return «next»

def «centered» («y» : Int) («s» : String) : Except String (Item Msg) := do
  return (Item.text (← sdiv (← chk (48 - (← chk ((← chk (4 * ((«s»).length : Int))) - 1)))) 2) «y» «s» Color.black)

def «pad3» («n» : Int) : Except String (String) := do
  if (decide («n» < 10)) then
    return ("00" ++ (toString «n»))
  if (decide («n» < 100)) then
    return ("0" ++ (toString «n»))
  return (toString «n»)

def «commas».go (fuel : Nat) («n» : Int) : Except String (String) :=
  match fuel with
  | 0 => throw "commas: out of fuel"
  | fuel + 1 => do
    if (decide («n» < 1000)) then
      return (toString «n»)
    return (((← «commas».go fuel (← sdiv «n» 1000)) ++ ",") ++ (← «pad3» (← smod «n» 1000)))

def «commas» («n» : Int) : Except String (String) := «commas».go 1000 «n»

def «dollars» («n» : Int) : Except String (String) := do
  if (decide («n» < 0)) then
    return ("-$" ++ (← «commas» (← chk (0 - «n»))))
  return ("$" ++ (← «commas» «n»))

def «view» («st» : State) : Except String (List (Item Msg)) := do
  if (decide ((«st»).«page» = Page.Home)) then
    let mut «items» := [(← «centered» 70 "BANK"), (← «centered» 62 "BALANCE"), (← «centered» 54 (← «dollars» («st»).«balance»)), (Item.button 12 4 24 11 "PAY" Color.blue Color.white Msg.Pay)]
    if (decide ((«st»).«last» > 0)) then
      «items» := («items» ++ [(← «centered» 40 ("LAST " ++ (← «dollars» («st»).«last»))), (Item.button 12 22 24 11 "UNDO" Color.red Color.white Msg.Undo)])
    return «items»
  let mut «items» := [(← «centered» 72 "PAY"), (← «centered» 65 ((← «dollars» («st»).«amount») ++ "?")), (Item.button 6 42 16 11 "-" Color.blue Color.white Msg.Minus), (Item.button 26 42 16 11 "+" Color.blue Color.white Msg.Plus), (Item.button 6 27 36 11 "OK" Color.green Color.white Msg.Ok), (Item.rect 6 10 36 11 Color.black), (Item.button 7 11 34 9 "CANCEL" Color.white Color.black Msg.Cancel)]
  if («st»).«nofunds» then
    «items» := («items» ++ [(Item.text 2 58 "NO FUNDS" Color.red)])
  return «items»

def «balance_never_negative» («st» : State) : Except String (Bool) := do
  return (decide ((«st»).«balance» ≥ 0))

def «undo_never_overpays» («st» : State) : Except String (Bool) := do
  return (decide ((← chk ((«st»).«balance» + («st»).«last»)) ≤ 1234))

def «amount_in_range» («st» : State) : Except String (Bool) := do
  return ((decide ((«st»).«amount» ≥ 5)) && (decide ((«st»).«amount» ≤ 100)))

end Proofs.Bank
