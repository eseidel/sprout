import apps.bank.Model
import apps.bank.Promises
import Sprout.Model
import Sprout.StringLemmas

/-! # Bank: proofs

Theorems that the translated app (`Model.lean`, generated from the `.sprout` files) keeps
its promises over every trace the platform can produce (`Sprout.Model`): any number of
taps anywhere and replies, in any order, each reply anything the bank's contract allows.
A promise is proved when its theorem `promise_<name>` is here and depends on no axioms
beyond Lean's own (`tools/prove` checks). -/

namespace Bank.Proof.Screens


open Sprout Sprout.Clean Sprout.Lemmas Promises.Bank

/-! ## Screens: what promises read from the display list -/

def screen (xs : List (Item Msg)) : List Value := xs.map (Item.toValue Msg.toValue)

theorem screen_append (a b : List (Item Msg)) : screen (a ++ b) = screen a ++ screen b := by
  simp [screen]

theorem labelledButtons_append (a b : List Value) (oy : Int) :
    labelledButtons (a ++ b) oy = labelledButtons a oy ++ labelledButtons b oy := by
  induction a with
  | nil => simp [labelledButtons]
  | cons v rest ih => cases v <;> simp [labelledButtons, ih]

theorem plainTexts_append (a b : List Value) (ox oy : Int) :
    plainTexts (a ++ b) ox oy = plainTexts a ox oy ++ plainTexts b ox oy := by
  induction a with
  | nil => simp [plainTexts]
  | cons v rest ih => cases v <;> simp [plainTexts, ih]

/-! ## Items that can't be part of choosing an amount

Buttons whose labels aren't amounts (`+10`) or `ALL`, `MAX` or `CLEAR`, and texts that
aren't the prompt `HOW MUCH?` or `AMOUNT:`. -/

/-- The test `amountButtons` applies to a button's label. -/
def adds (l : String) : Bool :=
  let digits := l.toList.filter fun c => c != '+' && c != '$' && c != ','
  l.startsWith "+" && !digits.isEmpty && digits.all Char.isDigit

def CalmText (s : String) : Prop :=
  s.toUpper ≠ "HOW MUCH?" ∧ s.toUpper.startsWith "AMOUNT:" = false

def CalmButton (l : String) : Prop :=
  l = "" ∨ (adds l.toUpper = false ∧ l.toUpper ≠ "ALL" ∧ l.toUpper ≠ "MAX" ∧ l.toUpper ≠ "CLEAR")

def CalmItem : Item Msg → Prop
  | .text _ _ s _ => CalmText s
  | .button _ _ _ _ l _ _ _ => CalmButton l
  | .rect .. => True
  | .group .. => False

theorem calmItem_text {x y : Int} {s : String} {c : Color} : CalmItem (.text x y s c) ↔ CalmText s := Iff.rfl
theorem calmItem_button {x y w h : Int} {l : String} {f i : Color} {m : Msg} :
    CalmItem (.button x y w h l f i m) ↔ CalmButton l := Iff.rfl
theorem calmItem_rect {x y w h : Int} {c : Color} : CalmItem (.rect x y w h c) ↔ True := Iff.rfl

def Calm (xs : List (Item Msg)) : Prop := ∀ x ∈ xs, CalmItem x

theorem calm_append {a b : List (Item Msg)} : Calm (a ++ b) ↔ Calm a ∧ Calm b := by
  simp [Calm, or_imp, forall_and]

theorem calm_nil : Calm [] := by simp [Calm]

theorem calm_cons {x : Item Msg} {xs : List (Item Msg)} : Calm (x :: xs) ↔ CalmItem x ∧ Calm xs := by
  simp [Calm]

theorem calmText_of_head {s : String} {c : Char} (h : s.toList.head? = some c)
    (hH : c.toUpper ≠ 'H') (hA : c.toUpper ≠ 'A') : CalmText s :=
  ⟨toUpper_ne_of_head h (by decide) hH (by decide), not_startsWith_of_head h (by decide) hA⟩

theorem calmButton_of_head {l : String} {c : Char} (h : l.toList.head? = some c)
    (hp : c.toUpper ≠ '+') (hA : c.toUpper ≠ 'A') (hM : c.toUpper ≠ 'M') (hC : c.toUpper ≠ 'C') :
    CalmButton l := by
  refine Or.inr ⟨?_, toUpper_ne_of_head h (by decide) hA (by decide),
    toUpper_ne_of_head h (by decide) hM (by decide), toUpper_ne_of_head h (by decide) hC (by decide)⟩
  have : l.toUpper.startsWith "+" = false := not_startsWith_of_head (p := "+") h (by decide) hp
  simp [adds, this]

/-! ## The drawing helpers -/

local macro "unfold_ok" h:ident : tactic =>
  `(tactic| simp only [bind_ok, pure_ok, ok_inj, chk_ok_iff, sdiv_ok_iff, smod_ok_iff,
      exists_eq_left, exists_eq_right, and_assoc, exists_and_left, exists_and_right,
      Except.pure, pure] at $h:ident)

/-- Drop the facts in front of the last one in a chain of `∃`s and `∧`s. -/
local macro "dig" h:ident : tactic =>
  `(tactic| repeat (first | (obtain ⟨_, $h:ident⟩ := ($h : ∃ _, _)) | (obtain ⟨_, $h:ident⟩ := ($h : _ ∧ _))))

/-- Take apart a chain `∃ x, f = .ok x ∧ ∃ y, …`, keeping each fact. -/
local macro "peel" h:ident : tactic =>
  `(tactic| repeat (first | (obtain ⟨_, _, $h:ident⟩ := ($h : ∃ _, _ ∧ _)) | (obtain ⟨_, $h:ident⟩ := ($h : _ ∧ _))))

theorem text_width_ok {s : String} {w : Int} (h : «text_width» s = .ok w) : w = 4 * s.length - 1 := by
  simp only [«text_width»] at h; unfold_ok h; omega

theorem centered_in_ok {x w y : Int} {s : String} {c : Color} {it : Item Msg}
    (h : «centered_in» x w y s c = .ok it) : ∃ x', it = .text x' y s c := by
  simp only [«centered_in»] at h; unfold_ok h
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := h
  exact ⟨_, h⟩

def IsRect (it : Item Msg) : Prop := ∃ x y w h c, it = .rect x y w h c

theorem centered_ok {y : Int} {s : String} {c : Color} {it : Item Msg}
    (h : «centered» y s c = .ok it) : ∃ x', it = .text x' y s c := by
  simp only [«centered»] at h; exact centered_in_ok h

theorem right_text_ok {r y : Int} {s : String} {c : Color} {it : Item Msg}
    (h : «right_text» r y s c = .ok it) : ∃ x', it = .text x' y s c := by
  simp only [«right_text»] at h; unfold_ok h; dig h; exact ⟨_, h⟩

theorem rounded_ok {x y w h : Int} {l : String} {f i : Color} {m : Msg} {xs : List (Item Msg)}
    (hr : «rounded» x y w h l f i m = .ok xs) :
    ∀ it ∈ xs, it = .button x y w h l f i m ∨ IsRect it := by
  simp only [«rounded»] at hr; unfold_ok hr; dig hr; subst hr
  intro it hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [IsRect]

theorem outlined_ok {x y w h : Int} {l : String} {m : Msg} {xs : List (Item Msg)}
    (hr : «outlined» x y w h l m = .ok xs) :
    ∀ it ∈ xs, it = .button x y w h "" .black .black m
      ∨ it = .button (x + 1) (y + 1) (w - 2) (h - 2) l .white .black m ∨ IsRect it := by
  simp only [«outlined»] at hr; unfold_ok hr
  obtain ⟨r, hr0, hr⟩ := hr
  dig hr; subst hr
  intro it hit
  rcases List.mem_append.mp hit with hit | hit
  · rcases rounded_ok hr0 it hit with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with h | h | h | h | h <;> subst h <;> simp [IsRect]

theorem right_arrow_ok {x y w : Int} {c : Color} {xs : List (Item Msg)}
    (hr : «right_arrow» x y w c = .ok xs) : ∀ it ∈ xs, IsRect it := by
  simp only [«right_arrow»] at hr; unfold_ok hr; dig hr; subst hr
  intro it hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with h | h | h <;> subst h <;> simp [IsRect]

theorem left_arrow_ok {x y w : Int} {c : Color} {xs : List (Item Msg)}
    (hr : «left_arrow» x y w c = .ok xs) : ∀ it ∈ xs, IsRect it := by
  simp only [«left_arrow»] at hr; unfold_ok hr; dig hr; subst hr
  intro it hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with h | h | h <;> subst h <;> simp [IsRect]

theorem account_name_ok {a : Account} {s : String} (h : «account_name» a = .ok s) :
    s = "CHECKING" ∨ s = "SAVINGS" := by
  simp only [«account_name»] at h
  split at h <;> simp [pure, Except.pure] at h <;> simp [h]

theorem other_ok {a b : Account} (h : «other» a = .ok b) : b ≠ a := by
  simp only [«other»] at h
  split at h <;> simp [pure, Except.pure] at h <;> subst h <;> cases a <;> simp_all

theorem dollars_ok {n : Int} {s : String} (h : «dollars» n = .ok s) :
    ∃ t, s = "$" ++ t ∨ s = "-$" ++ t := by
  simp only [«dollars»] at h
  split at h
  · unfold_ok h; dig h; exact ⟨_, Or.inr h⟩
  · unfold_ok h; dig h; exact ⟨_, Or.inl h⟩

theorem balance_text_ok {l : Ledger} {s : String} (h : «balance_text» l = .ok s) :
    s = "LOADING" ∨ s = "UNKNOWN" ∨ ∃ t, s = "$" ++ t ∨ s = "-$" ++ t := by
  simp only [«balance_text»] at h
  rw [bind_ok] at h; obtain ⟨_, -, h⟩ := h
  split at h
  · rw [bind_ok] at h; obtain ⟨b, -, hb⟩ := h; exact Or.inr (Or.inr (dollars_ok hb))
  · rw [bind_ok] at h; obtain ⟨_, -, h⟩ := h
    split at h
    · simp [pure, Except.pure] at h; exact Or.inl h.symm
    · simp [pure, Except.pure] at h; exact Or.inr (Or.inl h.symm)

theorem days_ago_ok {d n : Int} {s : String} (h : «days_ago» d n = .ok s) :
    s = "TODAY" ∨ ∃ k : Int, s = toString k ++ "D AGO" := by
  simp only [«days_ago»] at h
  split at h
  · simp [pure, Except.pure] at h; exact Or.inl h.symm
  · unfold_ok h; dig h; exact Or.inr ⟨_, h⟩

/-! ## Which labels are calm -/

theorem calmText_append {p t : String} {c : Char} (hp : p.toList.head? = some c)
    (hH : c.toUpper ≠ 'H') (hA : c.toUpper ≠ 'A') : CalmText (p ++ t) :=
  calmText_of_head (head_append hp) hH hA

theorem calmButton_append {p t : String} {c : Char} (hp : p.toList.head? = some c)
    (h1 : c.toUpper ≠ '+') (hA : c.toUpper ≠ 'A') (hM : c.toUpper ≠ 'M') (hC : c.toUpper ≠ 'C') :
    CalmButton (p ++ t) :=
  calmButton_of_head (head_append hp) h1 hA hM hC

theorem digit_toUpper {c : Char} (h : c.isDigit = true) : c.toUpper = c := by
  unfold Char.toUpper
  split
  · rename_i h'
    simp [Char.isDigit] at h h'
    exfalso
    have a := h'.1; have b := h.2
    rw [UInt32.le_iff_toNat_le] at a b
    simp at a b
    omega
  · rfl

theorem calmText_dollars {s : String} (h : ∃ t, s = "$" ++ t ∨ s = "-$" ++ t) : CalmText s := by
  obtain ⟨t, h | h⟩ := h <;> subst h
  · exact calmText_append (c := '$') (by decide) (by decide) (by decide)
  · exact calmText_append (c := '-') (by decide) (by decide) (by decide)

theorem calmText_name {s : String} (h : s = "CHECKING" ∨ s = "SAVINGS") (t : String) :
    CalmText (s ++ t) := by
  rcases h with h | h <;> subst h
  · exact calmText_append (c := 'C') (by decide) (by decide) (by decide)
  · exact calmText_append (c := 'S') (by decide) (by decide) (by decide)

theorem calmText_lit {s : String} {c : Char} (hp : s.toList.head? = some c)
    (hH : c.toUpper ≠ 'H') (hA : c.toUpper ≠ 'A') : CalmText s := calmText_of_head hp hH hA

theorem calmText_days {s : String} (h : s = "TODAY" ∨ ∃ k : Int, s = toString k ++ "D AGO") :
    CalmText s := by
  rcases h with h | ⟨k, h⟩ <;> subst h
  · exact calmText_lit (c := 'T') (by decide) (by decide) (by decide)
  · obtain ⟨c, hc, hd | hd⟩ := head_toString_int k
    · have := digit_toUpper hd
      refine calmText_append hc ?_ ?_ <;> rw [this] <;> intro e <;> subst e <;> simp at hd
    · subst hd; exact calmText_append hc (by decide) (by decide)

theorem up_append (s t : String) : up (s ++ t) = up s ++ up t := by
  simp [up, String.toList_append]

theorem toUpper_ne_of_take {l t : String} (h : (up l).take 2 ≠ t.toList.take 2) : l.toUpper ≠ t := by
  intro e; apply h; rw [← toUpper_toList, e]

theorem calmButton_of_two {l : String} {a b : Char} (h : (up l).take 2 = [a, b])
    (h1 : a ≠ '+') (hA : [a, b] ≠ ['A', 'L']) (hM : [a, b] ≠ ['M', 'A']) (hC : [a, b] ≠ ['C', 'L']) :
    CalmButton l := by
  refine Or.inr ⟨?_, toUpper_ne_of_take (by rw [h]; exact hA), toUpper_ne_of_take (by rw [h]; exact hM),
    toUpper_ne_of_take (by rw [h]; exact hC)⟩
  have : l.toUpper.startsWith "+" = false := by
    rw [String.startsWith_string_eq_false_iff, toUpper_toList]
    intro ⟨t, ht⟩
    have h' := congrArg (List.take 1) h
    rw [← ht] at h'
    simp at h'
    exact h1 h'.symm
  simp [adds, this]

/-! ## Calm pieces -/

theorem calm_rounded {x y w h : Int} {l : String} {f i : Color} {m : Msg} {xs : List (Item Msg)}
    (hr : «rounded» x y w h l f i m = .ok xs) (hl : CalmButton l) : Calm xs := by
  intro it hit
  rcases rounded_ok hr it hit with e | ⟨_, _, _, _, _, e⟩ <;> subst e
  · exact hl
  · trivial

theorem calm_outlined {x y w h : Int} {l : String} {m : Msg} {xs : List (Item Msg)}
    (hr : «outlined» x y w h l m = .ok xs) (hl : CalmButton l) : Calm xs := by
  intro it hit
  rcases outlined_ok hr it hit with e | e | ⟨_, _, _, _, _, e⟩ <;> subst e
  · exact Or.inl rfl
  · exact hl
  · trivial

theorem calm_rects {xs : List (Item Msg)} (h : ∀ it ∈ xs, IsRect it) : Calm xs := by
  intro it hit
  obtain ⟨_, _, _, _, _, e⟩ := h it hit; subst e; trivial

theorem calm_text {it : Item Msg} {y : Int} {s : String} {c : Color}
    (h : ∃ x', it = .text x' y s c) (hs : CalmText s) : CalmItem it := by
  obtain ⟨_, e⟩ := h; subst e; exact hs

theorem calmButton_lit {l : String} {c : Char} (hp : l.toList.head? = some c)
    (h1 : c.toUpper ≠ '+') (hA : c.toUpper ≠ 'A') (hM : c.toUpper ≠ 'M') (hC : c.toUpper ≠ 'C') :
    CalmButton l := calmButton_of_head hp h1 hA hM hC

theorem calmButton_mo {t : String} (p : String) (hp : (up p).take 2 = ['M', 'O']) : CalmButton (p ++ t) := by
  refine calmButton_of_two (a := 'M') (b := 'O') ?_ (by decide) (by decide) (by decide) (by decide)
  have hl : 2 ≤ (up p).length := by
    have := congrArg List.length hp
    simp only [List.length_take, List.length_cons, List.length_nil] at this
    omega
  rw [up_append, List.take_append_of_le_length hl, hp]

theorem calm_move_bar {st : State} {xs : List (Item Msg)} (h : «move_bar» st = .ok xs) : Calm xs := by
  simp only [«move_bar»] at h
  rw [bind_ok] at h; obtain ⟨_, -, h⟩ := h
  split at h
  · rw [bind_ok] at h; obtain ⟨_, -, h⟩ := h
    rw [bind_ok] at h; obtain ⟨_, -, h⟩ := h
    rw [String.append_assoc] at h
    exact calm_rounded h (calmButton_mo "MOVING " (by decide))
  rw [bind_ok] at h; obtain ⟨_, -, h⟩ := h
  split at h
  · simp only [bind_ok, pure_ok] at h
    obtain ⟨_, -, _, hn, _, -, _, -, _, hit, _, -, _, -, r, hr, rfl⟩ := h
    refine calm_append.mpr ⟨calm_cons.mpr ⟨calm_text (centered_ok hit) ?_, calm_nil⟩,
      calm_rounded hr (calmButton_mo "MOVED " (by decide))⟩
    rw [String.append_assoc]; exact calmText_name (account_name_ok hn) _
  rw [bind_ok] at h; obtain ⟨_, -, h⟩ := h
  split at h
  · have : "MOVE FAILED" = "MO" ++ "VE FAILED" := by decide
    rw [this] at h
    exact calm_rounded h (calmButton_mo "MO" (by decide))
  rw [bind_ok] at h; obtain ⟨_, -, h⟩ := h
  split at h
  · have : "MOVE MONEY" = "MO" ++ "VE MONEY" := by decide
    rw [this] at h
    exact calm_rounded h (calmButton_mo "MO" (by decide))
  · rw [bind_ok] at h; obtain ⟨it, hit, h⟩ := h
    simp [pure, Except.pure] at h; subst h
    exact calm_cons.mpr ⟨calm_text (centered_ok hit) (calmText_lit (c := 'T') (by decide) (by decide) (by decide)), calm_nil⟩

theorem calm_one {it : Item Msg} (h : CalmItem it) : Calm [it] := calm_cons.mpr ⟨h, calm_nil⟩

local macro "lit" : tactic => `(tactic| exact calmText_lit (by rfl) (by decide) (by decide))

theorem calm_heading {st : State} {xs : List (Item Msg)} (h : «heading» st = .ok xs) : Calm xs := by
  simp only [«heading»] at h
  rw [bind_ok] at h; obtain ⟨_, -, h⟩ := h
  split at h
  · exact calm_rounded h (calmButton_lit (c := 'O') (by rfl) (by decide) (by decide) (by decide) (by decide))
  · rw [bind_ok] at h; obtain ⟨it, hit, h⟩ := h
    simp [pure, Except.pure] at h; subst h
    exact calm_one (calm_text (centered_ok hit) (by lit))

theorem calm_load_failed {st : State} {xs : List (Item Msg)} (h : «load_failed» st = .ok xs) : Calm xs := by
  simp only [«load_failed»] at h
  unfold_ok h
  obtain ⟨a, ha, b, hb, c, hc, h⟩ := h
  have base : Calm ([a, b] ++ c) := calm_append.mpr ⟨calm_cons.mpr ⟨calm_text (centered_ok ha) (by lit),
    calm_one (calm_text (centered_ok hb) (by lit))⟩,
    calm_rounded hc (calmButton_lit (c := 'T') (by rfl) (by decide) (by decide) (by decide) (by decide))⟩
  obtain ⟨_, -, h⟩ := h
  split at h
  · rw [bind_ok] at h; obtain ⟨d, hd, h⟩ := h
    simp [pure, Except.pure] at h; subst h
    exact calm_append.mpr ⟨base, calm_move_bar hd⟩
  · simp [pure, Except.pure] at h; subst h; exact base

theorem calm_holds {y : Int} {st : State} {a : Account} {xs : List (Item Msg)}
    (h : «holds» y st a = .ok xs) : Calm xs := by
  simp only [«holds»] at h; unfold_ok h
  obtain ⟨n, hn, l, -, b, hb, it, hit, h⟩ := h
  subst h
  have hb' := balance_text_ok hb
  refine calm_cons.mpr ⟨?_, calm_one (calm_text (right_text_ok hit) ?_)⟩
  · have := calmText_name (account_name_ok hn) ""; rw [String.append_empty] at this; exact this
  · rcases hb' with e | e | e
    · subst e; lit
    · subst e; lit
    · exact calmText_dollars e

theorem calm_bar {p : Point} {u st z r : Int} {it : Item Msg} (h : «bar» p u st z r = .ok it) : CalmItem it := by
  simp only [«bar»] at h; unfold_ok h; peel h
  split at h <;> (unfold_ok h; peel h; subst h; trivial)

theorem calmText_two {s : String} {a b : Char} (h : (up s).take 2 = [a, b])
    (hH : [a, b] ≠ ['H', 'O']) (hA : a ≠ 'A') : CalmText s := by
  refine ⟨toUpper_ne_of_take (by rw [h]; exact hH), ?_⟩
  rw [String.startsWith_string_eq_false_iff, toUpper_toList]
  intro ⟨t, ht⟩
  have h' := congrArg (List.take 1) h
  rw [← ht] at h'
  simp at h'
  exact hA h'.symm

theorem calmText_name' {s : String} (h : s = "CHECKING" ∨ s = "SAVINGS") : CalmText s := by
  have := calmText_name h ""; rwa [String.append_empty] at this

theorem calmText_balance {s : String} (h : «balance_text» l = .ok s) : CalmText s := by
  rcases balance_text_ok h with e | e | e
  · subst e; exact calmText_lit (by rfl) (by decide) (by decide)
  · subst e; exact calmText_lit (by rfl) (by decide) (by decide)
  · exact calmText_dollars e

/-- One more way to prove a piece calm; each lemma below adds its own. -/
local syntax "calm_leaf" : tactic

/-- Prove `Calm` of a list put together from calm pieces, from the facts in context. -/
local macro "calm_solve" : tactic => `(tactic| repeat' (first
  | exact calm_nil
  | assumption
  | calm_leaf
  | (simp only [calmItem_text, calmItem_button, calmItem_rect])
  | (rw [calm_append]; constructor)
  | (rw [calm_cons]; constructor)
  | (with_reducible (refine calm_text (centered_ok ‹_›) ?_))
  | (with_reducible (refine calm_text (right_text_ok ‹_›) ?_))
  | (with_reducible (refine calm_text (centered_in_ok ‹_›) ?_))
  | (with_reducible (refine calm_rounded ‹_› ?_))
  | (with_reducible (refine calm_outlined ‹_› ?_))
  | (with_reducible (exact calm_holds ‹_›))
  | (with_reducible (exact calm_bar ‹_›))
  | (with_reducible (exact calm_entry_row ‹_›))
  | (with_reducible (exact calm_move_bar ‹_›))
  | (with_reducible (exact calm_rects (right_arrow_ok ‹_›)))
  | (with_reducible (exact calm_rects (left_arrow_ok ‹_›)))
  | exact calmText_lit (by rfl) (by decide) (by decide)
  | exact calmText_two (by rfl) (by decide) (by decide)
  | exact calmText_append (by rfl) (by decide) (by decide)
  | (with_reducible (exact calmText_dollars (dollars_ok ‹_›)))
  | (with_reducible (exact calmText_name (account_name_ok ‹_›) _))
  | (with_reducible (exact calmText_name' (account_name_ok ‹_›)))
  | (with_reducible (exact calmText_balance ‹_›))
  | (with_reducible (exact calmText_days (days_ago_ok ‹_›)))
  | exact calmButton_lit (by rfl) (by decide) (by decide) (by decide) (by decide)
  | exact calmButton_of_two (by rfl) (by decide) (by decide) (by decide) (by decide)
  | exact Or.inl rfl
  | exact trivial))

theorem calm_confirmation {st : State} {xs : List (Item Msg)} (h : «confirmation» st = .ok xs) : Calm xs := by
  simp only [«confirmation»] at h
  rw [bind_ok] at h; obtain ⟨o, -, h⟩ := h
  split at h <;>
  · unfold_ok h
    peel h
    subst h
    calm_solve

theorem calm_route {x : Int} {st : State} {xs : List (Item Msg)} (h : «route» x st = .ok xs) : Calm xs := by
  simp only [«route»] at h; unfold_ok h; peel h; subst h; calm_solve

theorem calm_swap_button {x y : Int} {xs : List (Item Msg)} (h : «swap_button» x y = .ok xs) : Calm xs := by
  simp only [«swap_button»] at h; unfold_ok h; peel h; subst h; calm_solve

local macro_rules | `(tactic| calm_leaf) => `(tactic| with_reducible exact calm_route ‹_›)
local macro_rules | `(tactic| calm_leaf) => `(tactic| with_reducible exact calm_swap_button ‹_›)

theorem calm_account_card {x : Int} {st : State} {a : Account} {m : Msg} {xs : List (Item Msg)}
    (h : «account_card» x st a m = .ok xs) : Calm xs := by
  simp only [«account_card»] at h
  rw [bind_ok] at h; obtain ⟨l, -, h⟩ := h
  split at h <;>
  · unfold_ok h; peel h; subst h; calm_solve

/-! ## What the promise reads off a screen -/

def Flat : Item Msg → Prop
  | .group .. => False
  | _ => True

theorem mem_labelledButtons {xs : List (Item Msg)} {b : String × Int × Int}
    (hb : b ∈ labelledButtons (screen xs) 0) (hf : ∀ it ∈ xs, Flat it) :
    ∃ x y w h l f i m, Item.button x y w h l f i m ∈ xs ∧ l ≠ "" ∧ b = (l.toUpper, y, h) := by
  induction xs with
  | nil => simp [screen, labelledButtons] at hb
  | cons it rest ih =>
    have ih' := fun hb => ih hb (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    cases it with
    | rect =>
      simp only [screen, List.map_cons, Item.toValue, labelledButtons] at hb
      obtain ⟨x, y, w, h, l, f, i, m, hm, e⟩ := ih' hb
      exact ⟨x, y, w, h, l, f, i, m, List.mem_cons_of_mem _ hm, e⟩
    | text =>
      simp only [screen, List.map_cons, Item.toValue, labelledButtons] at hb
      obtain ⟨x, y, w, h, l, f, i, m, hm, e⟩ := ih' hb
      exact ⟨x, y, w, h, l, f, i, m, List.mem_cons_of_mem _ hm, e⟩
    | button x y w h l f i m =>
      simp only [screen, List.map_cons, Item.toValue, labelledButtons] at hb
      rcases List.mem_append.mp hb with hb | hb
      · by_cases hl : l = ""
        · simp [hl] at hb
        · simp [hl] at hb; exact ⟨x, y, w, h, l, f, i, m, List.mem_cons_self, hl, by simp [hb]⟩
      · obtain ⟨x, y, w, h, l, f, i, m, hm, e⟩ := ih' hb
        exact ⟨x, y, w, h, l, f, i, m, List.mem_cons_of_mem _ hm, e⟩
    | group => exact absurd (hf _ List.mem_cons_self) id

theorem mem_plainTexts {xs : List (Item Msg)} {b : String × Int × Int × Int}
    (hb : b ∈ plainTexts (screen xs) 0 0) (hf : ∀ it ∈ xs, Flat it) :
    ∃ x y s c, Item.text x y s c ∈ xs ∧ b.1 = s.toUpper ∧ b.2.2.1 = y := by
  induction xs with
  | nil => simp [screen, plainTexts] at hb
  | cons it rest ih =>
    have ih' := fun hb => ih hb (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    cases it with
    | rect =>
      simp only [screen, List.map_cons, Item.toValue, plainTexts] at hb
      obtain ⟨x, y, s, c, hm, e⟩ := ih' hb
      exact ⟨x, y, s, c, List.mem_cons_of_mem _ hm, e⟩
    | button =>
      simp only [screen, List.map_cons, Item.toValue, plainTexts] at hb
      obtain ⟨x, y, s, c, hm, e⟩ := ih' hb
      exact ⟨x, y, s, c, List.mem_cons_of_mem _ hm, e⟩
    | text x y s c =>
      simp only [screen, List.map_cons, Item.toValue, plainTexts] at hb
      rcases List.mem_append.mp hb with hb | hb
      · by_cases hl : s = ""
        · simp [hl] at hb
        · simp [hl] at hb; exact ⟨x, y, s, c, List.mem_cons_self, by simp [hb]⟩
      · obtain ⟨x, y, s, c, hm, e⟩ := ih' hb
        exact ⟨x, y, s, c, List.mem_cons_of_mem _ hm, e⟩
    | group => exact absurd (hf _ List.mem_cons_self) id

theorem text_in_plainTexts {xs : List (Item Msg)} {x y : Int} {s : String} {c : Color}
    (hm : Item.text x y s c ∈ xs) (hs : s ≠ "") : ∃ b ∈ plainTexts (screen xs) 0 0, b.1 = s.toUpper := by
  induction xs with
  | nil => simp at hm
  | cons it rest ih =>
    rcases List.mem_cons.mp hm with e | hm
    · subst e
      refine ⟨(s.toUpper, 0 + x, 0 + y, (4 * s.length - 1 : Int)), ?_, rfl⟩
      simp [screen, Item.toValue, plainTexts, hs]
    · obtain ⟨b, hb, e⟩ := ih hm
      refine ⟨b, ?_, e⟩
      cases it <;> simp only [screen, List.map_cons, Item.toValue, plainTexts] at hb ⊢ <;>
        first | exact hb | exact List.mem_append_right _ hb | simp [hb]

/-! ## The promise, on one screen -/

/-- What `amountPromptAboveButtons` checks, as a test of a screen. -/
def amountOk (scr : List Value) : Bool :=
  let bs := labelledButtons scr
  let buttons := if bs.any (adds ·.1) then
      bs.filter fun (l, _, _) => adds l || l == "ALL" || l == "MAX" || l == "CLEAR" else []
  let prompts := (plainTexts scr).filter fun (l, _, _, _) => l == "HOW MUCH?" || l.startsWith "AMOUNT:"
  buttons.isEmpty
    || (!prompts.isEmpty && prompts.all fun (_, _, y, _) => buttons.all fun (_, by', h) => by' + h ≤ y)

theorem amountOk_holds (tr : Trace) : amountPromptAboveButtons.holds tr = amountOk tr.now.screen := rfl

/-- Items whose amount buttons are all at or below `T` and whose amount prompts are all at or above it. -/
def Good (T : Int) : Item Msg → Prop
  | .text _ y s _ => CalmText s ∨ T ≤ y
  | .button _ y _ h l _ _ _ => CalmButton l ∨ y + h ≤ T
  | .rect .. => True
  | .group .. => False

theorem flat_of_calm {it : Item Msg} (h : CalmItem it) : Flat it := by cases it <;> simp_all [CalmItem, Flat]
theorem flat_of_good {T : Int} {it : Item Msg} (h : Good T it) : Flat it := by cases it <;> simp_all [Good, Flat]
theorem good_of_calm {T : Int} {it : Item Msg} (h : CalmItem it) : Good T it := by
  cases it <;> simp_all [Good, CalmItem]

theorem howMuch_upper : "HOW MUCH?".toUpper = "HOW MUCH?" := by
  apply String.toList_inj.mp; rw [toUpper_toList]; decide

theorem amountOk_calm {xs : List (Item Msg)} (h : Calm xs) : amountOk (screen xs) = true := by
  have hf : ∀ it ∈ xs, Flat it := fun it hi => flat_of_calm (h it hi)
  have : (labelledButtons (screen xs)).any (adds ·.1) = false := by
    rw [List.any_eq_false]
    intro b hb
    obtain ⟨_, _, _, _, l, _, _, _, hm, hl, e⟩ := mem_labelledButtons hb hf
    subst e
    rcases h _ hm with h' | ⟨h', -⟩
    · exact absurd h' hl
    · simp [h']
  simp [amountOk, this]

theorem amountOk_good {xs : List (Item Msg)} {T : Int} (h : ∀ it ∈ xs, Good T it)
    {x y : Int} {c : Color} (hp : Item.text x y "HOW MUCH?" c ∈ xs) : amountOk (screen xs) = true := by
  have hf : ∀ it ∈ xs, Flat it := fun it hi => flat_of_good (h it hi)
  simp only [amountOk, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true]
  right
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨l, bx, by', bw⟩, hb, e⟩ := text_in_plainTexts hp (by decide)
    simp only at e; subst e
    intro hnil
    have : ("HOW MUCH?".toUpper, bx, by', bw) ∈ List.filter
        (fun x => x.fst == "HOW MUCH?" || x.fst.startsWith "AMOUNT:") (plainTexts (screen xs)) :=
      List.mem_filter.mpr ⟨hb, by simp [howMuch_upper]⟩
    rw [hnil] at this; simp at this
  · intro p hpm q hq
    obtain ⟨hpm, hpf⟩ := List.mem_filter.mp hpm
    obtain ⟨_, py, s, _, hsm, e1, e2⟩ := mem_plainTexts hpm hf
    have hT : T ≤ p.2.2.1 := by
      rcases h _ hsm with hc | hc
      · exfalso
        rw [e1] at hpf
        simp only [Bool.or_eq_true, beq_iff_eq] at hpf
        rcases hpf with hpf | hpf
        · exact hc.1 hpf
        · rw [hc.2] at hpf; contradiction
      · rw [e2]; exact hc
    split at hq
    · obtain ⟨hqm, hqf⟩ := List.mem_filter.mp hq
      obtain ⟨_, qy, _, qh, l, _, _, _, hlm, hl, e⟩ := mem_labelledButtons hqm hf
      subst e
      rcases h _ hlm with hc | hc
      · rcases hc with hc | ⟨ha, h1, h2, h3⟩
        · exact absurd hc hl
        · simp [ha, h1, h2, h3] at hqf
      · simp only [decide_eq_true_eq]; exact Int.le_trans hc hT
    · simp at hq

/-- A loop whose every pass keeps a calm list calm ends with a calm list. -/
theorem calm_loop {α σ : Type} (proj : σ → List (Item Msg)) {xs : List α} {init : σ}
    {f : α → σ → Except String (ForInStep σ)} {r : σ}
    (h : forIn xs init f = .ok r) (h0 : Calm (proj init))
    (hs : ∀ x s t, Calm (proj s) → f x s = .ok t → Calm (proj (match t with | .done b => b | .yield b => b))) :
    Calm (proj r) :=
  forIn_inv (fun s => Calm (proj s)) xs init f r h0 (fun x _ s hs' t ht => hs x s t hs' ht) h

theorem calm_graph {l : Ledger} {xs : List (Item Msg)} (h : «graph» l = .ok xs) : Calm xs := by
  simp only [«graph»] at h; unfold_ok h; peel h; subst h
  have hl := calm_loop (fun s : List (Item Msg) × Point => s.1) ‹forIn _ _ _ = _› (by calm_solve) (by
    intro x s t hs ht
    split at ht <;> (unfold_ok ht; peel ht; subst ht; simp only; first | exact calm_append.mpr ⟨hs, calm_entry_row ‹_›⟩ | exact calm_append.mpr ⟨hs, calm_one (calm_bar ‹_›)⟩ | exact hs))
  calm_solve

theorem calm_overview {st : State} {xs : List (Item Msg)} (h : «overview» st = .ok xs) : Calm xs := by
  simp only [«overview»] at h
  rw [bind_ok] at h; obtain ⟨_, -, h⟩ := h
  split at h
  · unfold_ok h; peel h; subst h; calm_solve
  · unfold_ok h; peel h
    split at h
    · unfold_ok h; peel h; subst h; calm_solve
    · unfold_ok h; peel h; subst h
      have := calm_graph ‹_›
      calm_solve

theorem calm_entry_row {y : Int} {e : Entry} {n : Int} {xs : List (Item Msg)}
    (h : «entry_row» y e n = .ok xs) : Calm xs := by
  simp only [«entry_row»] at h
  unfold_ok h; peel h
  split at h <;> split at h <;> (unfold_ok h; peel h; subst h; calm_solve)

theorem calm_transactions {l : Ledger} {xs : List (Item Msg)} (h : «transactions» l = .ok xs) : Calm xs := by
  simp only [«transactions»] at h
  unfold_ok h; peel h; subst h
  · refine calm_loop (fun s : List (Item Msg) × Int => s.1) ‹forIn _ _ _ = _› (by calm_solve) ?_
    intro x s t hs ht
    split at ht <;> (unfold_ok ht; peel ht; subst ht; simp only; first | exact calm_append.mpr ⟨hs, calm_entry_row ‹_›⟩ | exact calm_append.mpr ⟨hs, calm_one (calm_bar ‹_›)⟩ | exact hs)

theorem calm_details {l : Ledger} {xs : List (Item Msg)} (h : «details» l = .ok xs) : Calm xs := by
  simp only [«details»] at h
  rw [bind_ok] at h; obtain ⟨_, -, h⟩ := h
  split at h
  · unfold_ok h; peel h; subst h; calm_solve
  rw [bind_ok] at h; obtain ⟨_, -, h⟩ := h
  split at h
  · unfold_ok h; peel h; subst h; calm_solve
  · exact calm_transactions h

/-! ## Choosing an amount -/

def AllGood (T : Int) (xs : List (Item Msg)) : Prop := ∀ it ∈ xs, Good T it

theorem allGood_append {T : Int} {a b : List (Item Msg)} : AllGood T (a ++ b) ↔ AllGood T a ∧ AllGood T b := by
  simp [AllGood, or_imp, forall_and]

theorem allGood_cons {T : Int} {x : Item Msg} {xs : List (Item Msg)} :
    AllGood T (x :: xs) ↔ Good T x ∧ AllGood T xs := by
  simp [AllGood]

theorem allGood_of_calm {T : Int} {xs : List (Item Msg)} (h : Calm xs) : AllGood T xs :=
  fun it hi => good_of_calm (h it hi)

theorem good_rounded {T x y w h : Int} {l : String} {f i : Color} {m : Msg} {xs : List (Item Msg)}
    (hr : «rounded» x y w h l f i m = .ok xs) (hle : y + h ≤ T) : AllGood T xs := by
  intro it hit
  rcases rounded_ok hr it hit with e | ⟨_, _, _, _, _, e⟩ <;> subst e
  · exact Or.inr hle
  · trivial

theorem good_outlined {T x y w h : Int} {l : String} {m : Msg} {xs : List (Item Msg)}
    (hr : «outlined» x y w h l m = .ok xs) (hle : y + h ≤ T) : AllGood T xs := by
  intro it hit
  rcases outlined_ok hr it hit with e | e | ⟨_, _, _, _, _, e⟩ <;> subst e
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (by omega)
  · trivial

theorem good_text {T y : Int} {s : String} {c : Color} {it : Item Msg}
    (h : ∃ x', it = .text x' y s c) (hle : T ≤ y) : Good T it := by
  obtain ⟨_, e⟩ := h; subst e; exact Or.inr hle

local macro "good_solve" : tactic => `(tactic| repeat' (first
  | assumption
  | (rw [allGood_append]; constructor)
  | (rw [allGood_cons]; constructor)
  | (exact fun _ h => absurd h List.not_mem_nil)
  | (with_reducible (exact good_rounded ‹_› (by decide)))
  | (with_reducible (exact good_outlined ‹_› (by decide)))
  | ((with_reducible refine good_text (centered_ok ‹_›) ?_); decide)
  | (apply good_of_calm; calm_solve; done)
  | (apply allGood_of_calm; calm_solve; done)))

/-- A screen that keeps `amountPromptAboveButtons`: no amount buttons, or the prompt above them all. -/
def Fine (xs : List (Item Msg)) : Prop :=
  Calm xs ∨ (AllGood 92 xs ∧ ∃ x c, Item.text x 92 "HOW MUCH?" c ∈ xs)

theorem fine_append {a b : List (Item Msg)} (ha : Calm a) (hb : Fine b) : Fine (a ++ b) := by
  rcases hb with hb | ⟨hg, x, c, hm⟩
  · exact Or.inl (calm_append.mpr ⟨ha, hb⟩)
  · exact Or.inr ⟨allGood_append.mpr ⟨allGood_of_calm ha, hg⟩, x, c, List.mem_append_right _ hm⟩

theorem amountOk_fine {xs : List (Item Msg)} (h : Fine xs) : amountOk (screen xs) = true := by
  rcases h with h | ⟨hg, x, c, hm⟩
  · exact amountOk_calm h
  · exact amountOk_good hg hm

/-- Split a hypothesis `f … = .ok xs` into its cases and steps. -/
local macro "crack" h:ident : tactic =>
  `(tactic| (unfold_ok $h:ident; peel $h:ident; repeat' (split at $h:ident <;> (try unfold_ok $h:ident) <;> peel $h:ident)))

theorem calm_send_button {st : State} {xs : List (Item Msg)} (h : «send_button» st = .ok xs) : Calm xs := by
  simp only [«send_button»] at h
  crack h
  all_goals try subst h
  all_goals first
    | exact calm_rounded h (calmButton_mo "MOVE " (by decide))
    | calm_solve

theorem good_amount_buttons {xs : List (Item Msg)} (h : «amount_buttons» = .ok xs) : AllGood 92 xs := by
  simp only [«amount_buttons»] at h
  crack h
  subst h
  good_solve

theorem fine_how_much {st : State} {a b c : List (Item Msg)} (h : «how_much» st = .ok a)
    (hb : AllGood 92 b) (hc : Calm c) : Fine (a ++ b ++ c) := by
  simp only [«how_much»] at h
  crack h
  subst h
  refine Or.inr ⟨allGood_append.mpr ⟨allGood_append.mpr ⟨by good_solve, hb⟩, allGood_of_calm hc⟩, ?_⟩
  with_reducible obtain ⟨x, e⟩ := centered_ok (y := 92) (s := "HOW MUCH?") ‹_›
  subst e
  exact ⟨x, .black, by simp⟩

theorem fine_choosing {st : State} {xs : List (Item Msg)} (h : «choosing» st = .ok xs) : Fine xs := by
  simp only [«choosing»] at h
  crack h
  all_goals try subst h
  all_goals first
    | (apply Or.inl; calm_solve; done)
    | (simp only [List.append_assoc]
       repeat' (first | exact (by simpa only [List.append_assoc] using fine_how_much ‹_› (good_amount_buttons ‹_›) (calm_send_button ‹_›)) | refine fine_append (by calm_solve) ?_))

local macro_rules | `(tactic| calm_leaf) => `(tactic| with_reducible exact calm_confirmation ‹_›)
local macro_rules | `(tactic| calm_leaf) => `(tactic| with_reducible exact calm_heading ‹_›)
local macro_rules | `(tactic| calm_leaf) => `(tactic| with_reducible exact calm_overview ‹_›)
local macro_rules | `(tactic| calm_leaf) => `(tactic| with_reducible exact calm_account_card ‹_›)
local macro_rules | `(tactic| calm_leaf) => `(tactic| with_reducible exact calm_details ‹_›)
local macro_rules | `(tactic| calm_leaf) => `(tactic| with_reducible exact calm_load_failed ‹_›)

theorem fine_move_page {st : State} {xs : List (Item Msg)} (h : «move_page» st = .ok xs) : Fine xs := by
  simp only [«move_page»] at h
  rw [bind_ok] at h; obtain ⟨_, -, h⟩ := h
  split at h
  · exact Or.inl (calm_confirmation h)
  unfold_ok h; peel h
  split at h
  · unfold_ok h; peel h; subst h
    exact fine_append (by calm_solve) (fine_choosing ‹_›)
  crack h
  all_goals subst h
  all_goals (apply Or.inl; calm_solve; done)

theorem fine_view {st : State} {xs : List (Item Msg)} (h : «view» st = .ok xs) : Fine xs := by
  simp only [«view»] at h
  unfold_ok h; peel h
  split at h
  · exact Or.inl (calm_load_failed h)
  split at h
  · exact fine_move_page h
  crack h
  subst h
  apply Or.inl; calm_solve

/-! ## Promises kept -/

theorem promise_amount_prompt_above_buttons : Bank.model.Keeps amountPromptAboveButtons :=
  Bank.model.keeps_of_screens _ amountOk amountOk_holds fun _ _ h => amountOk_fine (fine_view h)

end Bank.Proof.Screens
