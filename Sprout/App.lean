import Sprout.Eval
import Sprout.Draw

/-!
# Apps

An app is a program with:

* `fn init() -> State`: the state it launches into;
* `fn view(st: State) -> List`: what to draw, as a display list;
* and what a button does, in one of two styles:
  - **handlers:** the button's action is a function `fn on_x(inout st: State)`, which may
    change the state it is handed and nothing else;
  - **messages:** the button's action is a value (an enum case), and
    `fn update(st: State, m: Msg) -> State` returns the new state.

The platform keeps the state between taps and routes each tap to the topmost button
under it (`hit`). A tap on no button changes nothing.
-/

namespace Sprout

def fuel : Nat := 1000000

def launch (p : Program) : M Value := do
  let (st, _) ← callFn p fuel "init" [] []
  pure st

def view (p : Program) (st : Value) : M (List Value) := do
  match ← callFn p fuel "view" [st] [false] with
  | (.list items, _) =>
    unless items.all Value.isDraw do throw "view must return a list of drawing items"
    pure items
  | (v, _) => throw s!"view must return a list, returned {v.show}"

def tap (p : Program) (st : Value) (pos : Pos) : M Value := do
  let items ← view p st
  match listHit items pos with
  | none => pure st
  | some (.fn h) =>
    let (_, finals) ← callFn p fuel h [st] [true]
    pure (finals.headD st)
  | some msg =>
    let (st', _) ← callFn p fuel "update" [st, msg] [false, false]
    pure st'

end Sprout
