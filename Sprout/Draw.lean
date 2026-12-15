module

public import Sprout.Value
public import Sprout.Syntax

/-!
# What a display list shows

The screen is a grid of pixels, `(0, 0)` at the bottom left, `y` up. Items later in a
list draw over earlier ones; anything not drawn is white. A group shows its items in its
own coordinates, clipped to its rectangle. Text is a fixed 3×5 font, 4 pixels per
character; lower case draws as upper case.

`hit` is where a tap goes: the action of the topmost button under it.
-/

@[expose] public section

namespace Sprout

abbrev Pos := Int × Int

structure Screen where
  width : Nat
  height : Nat

/-- The screen an app gets unless it declares one (`screen 96 160;`). -/
def phone : Screen := ⟨48, 80⟩

def Program.screenOf (p : Program) : Screen :=
  match p.screen with
  | some (w, h) => ⟨w, h⟩
  | none => phone

/-- Each glyph is 5 rows of 3 pixels, top row first; `#` is inked. -/
def glyph : Char → List String
  | '0' => ["###", "#.#", "#.#", "#.#", "###"]
  | '1' => [".#.", "##.", ".#.", ".#.", "###"]
  | '2' => ["###", "..#", "###", "#..", "###"]
  | '3' => ["###", "..#", "###", "..#", "###"]
  | '4' => ["#.#", "#.#", "###", "..#", "..#"]
  | '5' => ["###", "#..", "###", "..#", "###"]
  | '6' => ["###", "#..", "###", "#.#", "###"]
  | '7' => ["###", "..#", "..#", "..#", "..#"]
  | '8' => ["###", "#.#", "###", "#.#", "###"]
  | '9' => ["###", "#.#", "###", "..#", "###"]
  | 'A' => [".#.", "#.#", "###", "#.#", "#.#"]
  | 'B' => ["##.", "#.#", "##.", "#.#", "##."]
  | 'C' => ["###", "#..", "#..", "#..", "###"]
  | 'D' => ["##.", "#.#", "#.#", "#.#", "##."]
  | 'E' => ["###", "#..", "###", "#..", "###"]
  | 'F' => ["###", "#..", "###", "#..", "#.."]
  | 'G' => ["###", "#..", "#.#", "#.#", "###"]
  | 'H' => ["#.#", "#.#", "###", "#.#", "#.#"]
  | 'I' => ["###", ".#.", ".#.", ".#.", "###"]
  | 'J' => ["..#", "..#", "..#", "#.#", "###"]
  | 'K' => ["#.#", "#.#", "##.", "#.#", "#.#"]
  | 'L' => ["#..", "#..", "#..", "#..", "###"]
  | 'M' => ["#.#", "###", "###", "#.#", "#.#"]
  | 'N' => ["##.", "#.#", "#.#", "#.#", "#.#"]
  | 'O' => [".#.", "#.#", "#.#", "#.#", ".#."]
  | 'P' => ["###", "#.#", "###", "#..", "#.."]
  | 'Q' => ["###", "#.#", "#.#", "###", "..#"]
  | 'R' => ["##.", "#.#", "##.", "#.#", "#.#"]
  | 'S' => [".##", "#..", ".#.", "..#", "##."]
  | 'T' => ["###", ".#.", ".#.", ".#.", ".#."]
  | 'U' => ["#.#", "#.#", "#.#", "#.#", "###"]
  | 'V' => ["#.#", "#.#", "#.#", "#.#", ".#."]
  | 'W' => ["#.#", "#.#", "###", "###", "#.#"]
  | 'X' => ["#.#", "#.#", ".#.", "#.#", "#.#"]
  | 'Y' => ["#.#", "#.#", ".#.", ".#.", ".#."]
  | 'Z' => ["###", "..#", ".#.", "#..", "###"]
  | '$' => [".##", "##.", ".#.", ".##", "##."]
  | ',' => ["...", "...", "...", ".#.", "#.."]
  | '.' => ["...", "...", "...", "...", ".#."]
  | '-' => ["...", "...", "###", "...", "..."]
  | ':' => ["...", ".#.", "...", ".#.", "..."]
  | '?' => ["###", "..#", ".##", "...", ".#."]
  | '!' => [".#.", ".#.", ".#.", "...", ".#."]
  | '+' => ["...", ".#.", "###", ".#.", "..."]
  | _ => ["...", "...", "...", "...", "..."]

def textWidth (s : String) : Int := 4 * s.length - 1

/-- Is the pixel `(dx, dy)` from the text's bottom-left corner inked? -/
def inked (s : String) (dx dy : Int) : Bool :=
  if dx < 0 ∨ dy < 0 ∨ dy ≥ 5 then false
  else
    let col := dx.toNat % 4
    let row := 4 - dy.toNat
    if col < 3 then
      match s.toList[dx.toNat / 4]? with
      | some c => ((glyph c.toUpper)[row]?.bind fun r => r.toList[col]?) == some '#'
      | none => false
    else false

def inside (x y w h : Int) (p : Pos) : Bool :=
  decide (x ≤ p.1 ∧ p.1 < x + w ∧ y ≤ p.2 ∧ p.2 < y + h)

mutual

/-- The color one item gives pixel `p`, if it covers it. -/
def itemPixel : Value → Pos → Option Color
  | .rect x y w h c, p => if inside x y w h p then some c else none
  | .text x y s c, p => if inked s (p.1 - x) (p.2 - y) then some c else none
  | .button x y w h l fill ink _, p =>
    if inside x y w h p then
      let lx := x + (w - textWidth l) / 2
      let ly := y + (h - 5) / 2
      some (if inked l (p.1 - lx) (p.2 - ly) then ink else fill)
    else none
  | .group x y w h items, p =>
    if inside x y w h p then listPixel items (p.1 - x, p.2 - y) else none
  | _, _ => none

/-- The topmost item's color at `p`. -/
def listPixel : List Value → Pos → Option Color
  | [], _ => none
  | v :: vs, p =>
    match listPixel vs p with
    | some c => some c
    | none => itemPixel v p

end

def pixel (items : List Value) (p : Pos) : Color := (listPixel items p).getD .white

mutual

/-- The action of the button under `p`, if any. -/
def itemHit : Value → Pos → Option Value
  | .button x y w h _ _ _ act, p => if inside x y w h p then some act else none
  | .group x y w h items, p =>
    if inside x y w h p then listHit items (p.1 - x, p.2 - y) else none
  | _, _ => none

def listHit : List Value → Pos → Option Value
  | [], _ => none
  | v :: vs, p =>
    match listHit vs p with
    | some a => some a
    | none => itemHit v p

end

end Sprout
