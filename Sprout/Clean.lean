module

public import Sprout.Value
public import Sprout.Draw
public import Sprout.Eval

/-!
# Clean models: what translated programs are written against

`Sprout.Emit` translates a program into ordinary Lean functions ("the clean model"):
structs become structures, enums become inductive types, and every function returns
`Except String`, failing exactly where the interpreter would (overflow, division by
zero, running out of fuel in a recursive function). Properties are proved about the
clean model.

The translation should be checked against the interpreter by testing on random taps.
-/

@[expose] public section

namespace Sprout.Clean

/-- A display-list item whose buttons carry actions of type `α`. -/
inductive Item (α : Type) where
  | rect : Int → Int → Int → Int → Color → Item α
  | text : Int → Int → String → Color → Item α
  | button : Int → Int → Int → Int → String → Color → Color → α → Item α
  | group : Int → Int → Int → Int → List (Item α) → Item α

def chk (n : Int) : Except String Int :=
  if intMin ≤ n ∧ n ≤ intMax then .ok n else .error s!"overflow: {n}"

def sdiv (a b : Int) : Except String Int :=
  if b = 0 then .error "division by zero" else chk (a.tdiv b)

def smod (a b : Int) : Except String Int :=
  if b = 0 then .error "division by zero" else chk (a.tmod b)

theorem chk_ok {n : Int} (h1 : -2147483648 ≤ n) (h2 : n ≤ 2147483647) : chk n = .ok n := by
  simp [chk, intMin, intMax, h1, h2]

theorem sdiv_ok {a b : Int} (hb : b ≠ 0) (h1 : -2147483648 ≤ a.tdiv b)
    (h2 : a.tdiv b ≤ 2147483647) : sdiv a b = .ok (a.tdiv b) := by
  simp [sdiv, hb, chk_ok h1 h2]

theorem smod_ok {a b : Int} (hb : b ≠ 0) (h1 : -2147483648 ≤ a.tmod b)
    (h2 : a.tmod b ≤ 2147483647) : smod a b = .ok (a.tmod b) := by
  simp [smod, hb, chk_ok h1 h2]

mutual
def itemHit {α : Type} : Item α → Pos → Option α
  | .button x y w h _ _ _ a, p => if inside x y w h p then some a else none
  | .group x y w h items, p => if inside x y w h p then listHit items (p.1 - x, p.2 - y) else none
  | _, _ => none

def listHit {α : Type} : List (Item α) → Pos → Option α
  | [], _ => none
  | v :: vs, p =>
    match listHit vs p with
    | some a => some a
    | none => itemHit v p
end

/-- The interpreter's value for an item, given how to show an action. -/
def Item.toValue {α : Type} (act : α → Value) : Item α → Value
  | .rect x y w h c => .rect x y w h c
  | .text x y s c => .text x y s c
  | .button x y w h l f i a => .button x y w h l f i (act a)
  | .group x y w h items => .group x y w h (items.attach.map fun ⟨v, _⟩ => Item.toValue act v)

/-- `at(xs, i)`. -/
def atE {α : Type} (xs : List α) (i : Int) : Except String α :=
  if h : 0 ≤ i ∧ i.toNat < xs.length then .ok xs[i.toNat]
  else .error s!"at: index {i} is outside a list of {xs.length}"

/-- One tap, in the messages style: the topmost button's action goes to `update`. -/
def tapMsg {S α : Type} (view : S → Except String (List (Item α)))
    (update : S → α → Except String S) (st : S) (p : Pos) : Except String S := do
  let items ← view st
  match listHit items p with
  | none => pure st
  | some a => update st a

/-- The state after a sequence of taps from `st`. -/
def tapsMsg {S α : Type} (view : S → Except String (List (Item α)))
    (update : S → α → Except String S) (st : S) : List Pos → Except String S
  | [] => pure st
  | p :: ps => do tapsMsg view update (← tapMsg view update st p) ps

end Sprout.Clean
