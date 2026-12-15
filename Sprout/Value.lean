module

public import Sprout.Syntax

/-!
# Values

Values are never shared: every assignment, argument and field holds its own copy, so
nothing a function holds can change unless the function changes it (an `inout`
argument is copied in and copied back out when the call returns).

Drawing is values too. A view returns a display list: rectangles, text, buttons and
groups (a child's display list in its own coordinates, clipped to its rectangle).
-/

@[expose] public section

namespace Sprout

/-- The 8-color palette. -/
inductive Color where
  | black | blue | green | cyan | red | magenta | yellow | white
  deriving Repr, DecidableEq, Inhabited

def Color.ofName : String → Option Color
  | "Black" => some .black | "Blue" => some .blue | "Green" => some .green
  | "Cyan" => some .cyan | "Red" => some .red | "Magenta" => some .magenta
  | "Yellow" => some .yellow | "White" => some .white
  | _ => none

def Color.index : Color → Nat
  | .black => 0 | .blue => 1 | .green => 2 | .cyan => 3
  | .red => 4 | .magenta => 5 | .yellow => 6 | .white => 7

inductive Value where
  | unit
  | int : Int → Value
  | bool : Bool → Value
  | str : String → Value
  | list : List Value → Value
  /-- A struct value: its type and fields. -/
  | record : String → List (String × Value) → Value
  /-- An enum case: `Enum.Case`. -/
  | tag : String → String → Value
  /-- A function, by name (for button handlers). -/
  | fn : String → Value
  /-- `rect(x, y, w, h, color)` -/
  | rect : Int → Int → Int → Int → Color → Value
  /-- `text(x, y, s, color)`: bottom-left corner at `(x, y)`. -/
  | text : Int → Int → String → Color → Value
  /-- `button(x, y, w, h, label, fill, ink, action)` -/
  | button : Int → Int → Int → Int → String → Color → Color → Value → Value
  /-- `group(x, y, w, h, items)` -/
  | group : Int → Int → Int → Int → List Value → Value
  /-- A capability to talk to a server: its type (`Bank`) and the requests sent through it
  that the platform hasn't collected yet. Only the platform makes these. -/
  | cap : String → List Value → Value
  deriving Inhabited

mutual

def Value.show : Value → String
  | .unit => "()"
  | .int n => toString n
  | .bool b => toString b
  | .str s => s!"\"{s}\""
  | .list vs => "[" ++ Value.showList vs ++ "]"
  | .record n fs => n ++ " { " ++ Value.showFields fs ++ " }"
  | .tag e c => s!"{e}.{c}"
  | .fn f => f
  | .rect x y w h _ => s!"rect({x}, {y}, {w}, {h})"
  | .text x y s _ => s!"text({x}, {y}, \"{s}\")"
  | .button x y w h l _ _ a => s!"button({x}, {y}, {w}, {h}, \"{l}\", {a.show})"
  | .group x y w h vs => s!"group({x}, {y}, {w}, {h}, [{Value.showList vs}])"
  | .cap t sent => s!"<{t} capability{if sent.isEmpty then "" else s!", sent [{Value.showList sent}]"}>"

/-- The values, separated by commas. -/
def Value.showList : List Value → String
  | [] => ""
  | [v] => v.show
  | v :: vs => v.show ++ ", " ++ Value.showList vs

def Value.showFields : List (String × Value) → String
  | [] => ""
  | [(k, v)] => s!"{k}: {v.show}"
  | (k, v) :: fs => s!"{k}: {v.show}, " ++ Value.showFields fs

end

def Value.isDraw : Value → Bool
  | .rect .. | .text .. | .button .. | .group .. => true
  | _ => false

/-- Does `v` have type `t`? -/
def Value.hasTy (v : Value) (t : Ty) : Bool :=
  match t, v with
  | .unit, .unit | .int, .int _ | .bool, .bool _ | .string, .str _ | .list _, .list _
  | .fn, .fn _ => true
  | .draw, v => v.isDraw
  | .named n, .record m _ => n == m
  | .named n, .tag m _ => n == m
  | .named n, .cap m _ => n == m
  | _, _ => false

end Sprout
