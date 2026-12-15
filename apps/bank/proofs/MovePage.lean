import apps.bank.proofs.Listed

/-! # Bank: the page for moving money isn't taken for the home screen

`isHome` tells the home screen by what is on it: a graph, transactions, the failure
message, or a button offering to move money with no amount to choose. The move page has
none of these. -/

namespace Bank.Proof.MovePage
open Sprout Sprout.Clean Sprout.Lemmas Promises.Bank Bank.Proof.Screens Bank.Proof.Text Bank.Proof.Listed

local macro "unfold_ok" h:ident : tactic =>
  `(tactic| simp only [bind_ok, pure_ok, ok_inj, chk_ok_iff, sdiv_ok_iff, smod_ok_iff,
      exists_eq_left, exists_eq_right, and_assoc, exists_and_left, exists_and_right,
      Except.pure, pure] at $h:ident)

local macro "peel" h:ident : tactic =>
  `(tactic| repeat (first | (obtain ⟨_, _, $h:ident⟩ := ($h : ∃ _, _ ∧ _)) | (obtain ⟨_, $h:ident⟩ := ($h : _ ∧ _))))

local macro "crack" h:ident : tactic =>
  `(tactic| (unfold_ok $h:ident; peel $h:ident; repeat' (split at $h:ident <;> (try unfold_ok $h:ident) <;> peel $h:ident)))

/-! ## Words -/

abbrev failure : String := "FAILED TO LOAD ACCOUNT"

/-- A text that is neither a day nor the failure message. -/
def TextOk (s : String) : Prop := daysBack? s.toUpper = none ∧ s ≠ failure

def textCheck (s : String) : Bool :=
  s.toUpper != "TODAY" && s.toUpper != "YESTERDAY" && s != failure
    && match s.toUpper.toList.head? with | some c => !c.isDigit | none => false

theorem textOk_lit {s : String} (h : textCheck s = true) : TextOk s := by
  simp only [textCheck, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  split at h4
  · rename_i c hc
    exact ⟨daysBack?_none h1 h2 hc (by simpa using h4), h3⟩
  · cases h4

theorem textOk_head {s : String} {c : Char} (h : s.toList.head? = some c) (hT : c.toUpper ≠ 'T')
    (hY : c.toUpper ≠ 'Y') (hF : c ≠ 'F') (hd : c.toUpper.isDigit = false) : TextOk s := by
  refine ⟨noDays_of_head h hT hY hd, ?_⟩
  rintro rfl
  rw [show failure.toList.head? = some 'F' by decide] at h
  cases h; exact hF rfl

theorem textOk_dollars {n : Int} {s : String} (h : «dollars» n = .ok s) : TextOk s := by
  obtain ⟨t, h | h⟩ := dollars_ok h <;> subst h
  · exact textOk_head (c := '$') (head_append (by decide)) (by decide) (by decide) (by decide) (by decide)
  · exact textOk_head (c := '-') (head_append (by decide)) (by decide) (by decide) (by decide) (by decide)

theorem textOk_balance {l : Ledger} {s : String} (h : «balance_text» l = .ok s) : TextOk s := by
  rcases balance_text_ok h with rfl | rfl | ⟨t, rfl | rfl⟩
  · exact textOk_lit (by decide +kernel)
  · exact textOk_lit (by decide +kernel)
  · exact textOk_head (c := '$') (head_append (by decide)) (by decide) (by decide) (by decide) (by decide)
  · exact textOk_head (c := '-') (head_append (by decide)) (by decide) (by decide) (by decide) (by decide)

theorem textOk_name {a : Account} {s : String} (h : «account_name» a = .ok s) :
    TextOk s ∧ TextOk ("FROM " ++ s) ∧ TextOk ("TO " ++ s) ∧ TextOk (s ++ " IS EMPTY") ∧ TextOk (s ++ " HOLDS LESS") := by
  rcases account_name_ok h with rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact textOk_lit (by decide +kernel)

def offerCheck (l : String) : Bool :=
  (match splitF l.toUpper.toUpper "MOVE" 100 0 0 0 [] with | some [_] => true | _ => false)
    && match splitF l.toUpper.toUpper "TRANSFER" 100 0 0 0 [] with | some [_] => true | _ => false

/-- A label that doesn't offer to move money. -/
theorem offers_lit {l : String} (h : offerCheck l = true) : offersMove l.toUpper = false := by
  simp only [offerCheck, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  split at h1 <;> try contradiction
  rename_i e1
  split at h2 <;> try contradiction
  rename_i e2
  simp [offersMove, mentions, splitOn_of 100 (by decide) e1, splitOn_of 100 (by decide) e2]

/-! ## Items -/

/-- An item no promise takes for a part of the home screen. If `strict`, its button doesn't
offer to move money. -/
def ItemOk (strict : Bool) : Item Msg → Prop
  | .text _ _ s _ => TextOk s
  | .button _ _ _ _ l _ _ _ => l ≠ failure ∧ (strict = true → l = "" ∨ offersMove l.toUpper = false)
  | .rect .. => True
  | .group .. => False

/-- Every rectangle is white, part of the arrow between the accounts, or part of a button. -/
def RectsOk (xs : List (Item Msg)) : Prop := ∀ x y w h c, Item.rect x y w h c ∈ xs →
  c = .white ∨ (33 ≤ x ∧ x + w ≤ 53) ∨ ∃ bx b_y bw bh l f i m, Item.button bx b_y bw bh l f i m ∈ xs ∧
    x < bx + bw ∧ bx < x + w ∧ y < b_y + bh ∧ b_y < y + h

def Ok (strict : Bool) (xs : List (Item Msg)) : Prop := (∀ it ∈ xs, ItemOk strict it) ∧ RectsOk xs

theorem ok_append {b : Bool} {p q : List (Item Msg)} (hp : Ok b p) (hq : Ok b q) : Ok b (p ++ q) := by
  refine ⟨fun it h => (List.mem_append.mp h).elim (hp.1 it) (hq.1 it), fun x y w h c hm => ?_⟩
  rcases List.mem_append.mp hm with hm | hm
  · rcases hp.2 x y w h c hm with h | h | ⟨bx, b_y, bw, bh, l, f, i, m, hb, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨bx, b_y, bw, bh, l, f, i, m, List.mem_append_left _ hb, h⟩)
  · rcases hq.2 x y w h c hm with h | h | ⟨bx, b_y, bw, bh, l, f, i, m, hb, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨bx, b_y, bw, bh, l, f, i, m, List.mem_append_right _ hb, h⟩)

theorem ok_nil {b : Bool} : Ok b [] := ⟨by simp, by intro _ _ _ _ _ h; cases h⟩

theorem ok_text {b : Bool} {it : Item Msg} {xs : List (Item Msg)} {y : Int} {s : String} {c : Color}
    (h : ∃ x', it = .text x' y s c) (hs : TextOk s) (hx : Ok b xs) : Ok b (it :: xs) := by
  obtain ⟨_, rfl⟩ := h
  refine ok_append (p := [_]) ⟨?_, ?_⟩ hx
  · intro it h; simp only [List.mem_singleton] at h; subst h; exact hs
  · intro _ _ _ _ _ h; simp at h

theorem Ok.weaken {xs : List (Item Msg)} {b : Bool} (h : Ok true xs) : Ok b xs := by
  refine ⟨fun it hi => ?_, h.2⟩
  have := h.1 it hi
  cases it <;> simp_all [ItemOk]

/-- A button, and rectangles that are white or inside it. -/
theorem ok_button {b : Bool} {x y w h : Int} {l : String} {f i : Color} {m : Msg} {rs : List (Item Msg)}
    (hl : l ≠ failure) (ho : b = true → l = "" ∨ offersMove l.toUpper = false)
    (hr : ∀ it ∈ rs, ∃ x' y' w' h' c, it = .rect x' y' w' h' c ∧ (c = .white ∨
      x' < x + w ∧ x < x' + w' ∧ y' < y + h ∧ y < y' + h')) : Ok b (.button x y w h l f i m :: rs) := by
  refine ⟨fun it hi => ?_, fun x' y' w' h' c hm => ?_⟩
  · rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨hl, ho⟩
    · obtain ⟨_, _, _, _, _, rfl, _⟩ := hr it hi; trivial
  · rcases List.mem_cons.mp hm with hm | hm
    · cases hm
    · obtain ⟨_, _, _, _, _, e, h⟩ := hr _ hm
      cases e
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨_, _, _, _, _, _, _, _, List.mem_cons_self, h⟩)

theorem ok_rounded {b : Bool} {x y w h : Int} {l : String} {f i : Color} {m : Msg} {xs : List (Item Msg)}
    (hr : «rounded» x y w h l f i m = .ok xs) (hl : l ≠ failure)
    (ho : b = true → l = "" ∨ offersMove l.toUpper = false) : Ok b xs := by
  simp only [«rounded»] at hr; unfold_ok hr; peel hr; subst hr
  refine ok_button hl ho fun it hi => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h | h | h | h | h | h | h | h <;> exact ⟨_, _, _, _, _, h, Or.inl rfl⟩

theorem ok_outlined {b : Bool} {x y w h : Int} {l : String} {m : Msg} {xs : List (Item Msg)}
    (hr : «outlined» x y w h l m = .ok xs) (hw : 3 ≤ w) (hh : 3 ≤ h) (hl : l ≠ failure)
    (ho : b = true → l = "" ∨ offersMove l.toUpper = false) : Ok b xs := by
  simp only [«outlined»] at hr; unfold_ok hr
  obtain ⟨r, hr0, hr⟩ := hr
  peel hr; subst hr
  refine ok_append (ok_rounded hr0 (by decide) (fun _ => Or.inl rfl)) (ok_button hl ho fun it hi => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h | h | h | h <;> exact ⟨_, _, _, _, _, h, Or.inr (by omega)⟩

theorem ok_rects {b : Bool} {xs : List (Item Msg)}
    (h : ∀ it ∈ xs, ∃ x y w h c, it = .rect x y w h c ∧ (c = .white ∨ 33 ≤ x ∧ x + w ≤ 53)) : Ok b xs := by
  refine ⟨fun it hi => ?_, fun x y w h' c hm => ?_⟩
  · obtain ⟨_, _, _, _, _, rfl, _⟩ := h it hi; trivial
  · obtain ⟨_, _, _, _, _, e, h⟩ := h _ hm
    cases e
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem ok_right_arrow {b : Bool} {x y w : Int} {c : Color} {xs : List (Item Msg)}
    (hr : «right_arrow» x y w c = .ok xs) (h : c = .white ∨ 33 ≤ x ∧ x + w ≤ 53 ∧ 3 ≤ w) : Ok b xs := by
  simp only [«right_arrow»] at hr; unfold_ok hr; peel hr; subst hr
  refine ok_rects fun it hi => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with e | e | e <;> exact ⟨_, _, _, _, _, e, h.imp id (by omega)⟩

theorem ok_left_arrow {b : Bool} {x y w : Int} {xs : List (Item Msg)}
    (hr : «left_arrow» x y w .white = .ok xs) : Ok b xs := by
  simp only [«left_arrow»] at hr; unfold_ok hr; peel hr; subst hr
  refine ok_rects fun it hi => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with e | e | e <;> exact ⟨_, _, _, _, _, e, Or.inl rfl⟩

/-! ## The pieces of the page -/

theorem ok_route {b : Bool} {x : Int} {st : State} {xs : List (Item Msg)} (h : «route» x st = .ok xs)
    (hx : x = 3 ∨ x = 12) : Ok b xs := by
  simp only [«route», «text_width»] at h; unfold_ok h
  obtain ⟨_, -, n, hn, _, _, _, _, _, _, _, _, _, _, _, -, _, -, n', hn', r, hr, rfl⟩ := h
  refine ok_append (ok_text ⟨_, rfl⟩ (textOk_name hn).1 (ok_text ⟨_, rfl⟩ (textOk_name hn').1 ok_nil))
    (ok_right_arrow hr (Or.inr ?_))
  have : (n.length : Int) = 8 ∨ (n.length : Int) = 7 := by
    rcases account_name_ok hn with rfl | rfl <;> decide
  omega

theorem ok_swap_button {b : Bool} {x y : Int} {xs : List (Item Msg)} (h : «swap_button» x y = .ok xs) : Ok b xs := by
  simp only [«swap_button»] at h; unfold_ok h; peel h; subst h
  exact ok_append (ok_append (ok_rounded ‹_› (by decide) (fun _ => Or.inl rfl)) (ok_right_arrow ‹_› (Or.inl rfl)))
    (ok_left_arrow ‹_›)

theorem ok_holds {b : Bool} {y : Int} {st : State} {a : Account} {xs : List (Item Msg)}
    (h : «holds» y st a = .ok xs) : Ok b xs := by
  simp only [«holds»] at h; unfold_ok h
  obtain ⟨n, hn, l, -, t, ht, it, hit, h⟩ := h
  subst h
  exact ok_text ⟨_, rfl⟩ (textOk_name hn).1 (ok_text (right_text_ok hit) (textOk_balance ht) ok_nil)

/-- Prove that a text is ok. -/
local macro "words" : tactic => `(tactic| first
  | (with_reducible exact textOk_dollars ‹_›)
  | (with_reducible exact (textOk_name ‹_›).1)
  | (with_reducible exact (textOk_name ‹_›).2.1)
  | (with_reducible exact (textOk_name ‹_›).2.2.1)
  | (with_reducible exact (textOk_name ‹_›).2.2.2.1)
  | (with_reducible exact (textOk_name ‹_›).2.2.2.2)
  | exact textOk_lit (by decide +kernel)
  | exact textOk_head (c := 'M') (head_append (by decide)) (by decide) (by decide) (by decide) (by decide))

/-- Prove `Ok` of a list put together from ok pieces, from the facts in context. -/
local macro "ok_solve" : tactic => `(tactic| repeat' (first
  | exact ok_nil
  | assumption
  | (with_reducible refine ok_append ?_ ?_)
  | ((with_reducible refine ok_text (centered_ok ‹_›) ?_ ?_); words)
  | (with_reducible exact ok_holds ‹_›)
  | (with_reducible exact ok_swap_button ‹_›)
  | ((with_reducible refine ok_route ‹_› ?_); decide)
  | ((with_reducible refine ok_rounded ‹_› ?_ ?_) <;> first | decide | exact fun _ => Or.inr (offers_lit (by decide +kernel)))
  | ((with_reducible refine ok_outlined ‹_› ?_ ?_ ?_ ?_) <;> first | decide | exact fun _ => Or.inr (offers_lit (by decide +kernel)))))

theorem ok_confirmation {st : State} {xs : List (Item Msg)} (h : «confirmation» st = .ok xs) : Ok true xs := by
  simp only [«confirmation»] at h
  rw [bind_ok] at h; obtain ⟨o, -, h⟩ := h
  split at h <;>
  · unfold_ok h; peel h; subst h; ok_solve

theorem ok_how_much {st : State} {xs : List (Item Msg)} (h : «how_much» st = .ok xs) : Ok false xs := by
  simp only [«how_much»] at h; unfold_ok h; peel h; subst h; ok_solve

theorem ok_send_button {st : State} {xs : List (Item Msg)} (h : «send_button» st = .ok xs) : Ok false xs := by
  simp only [«send_button»] at h
  crack h
  · refine ok_rounded h ?_ (fun h => by cases h)
    intro e
    have := congrArg (fun s : String => s.toList.head?) e
    rw [head_append (c := 'M') (by decide), show failure.toList.head? = some 'F' by decide] at this
    cases this
  · subst h; ok_solve
  · subst h; ok_solve

/-- Is there a button `+1`? -/
def HasPlus (xs : List (Item Msg)) : Prop := ∃ x y w h f i m, Item.button x y w h "+1" f i m ∈ xs

theorem ok_amount_buttons {xs : List (Item Msg)} (h : «amount_buttons» = .ok xs) : Ok false xs ∧ HasPlus xs := by
  simp only [«amount_buttons», bind_ok, pure_ok] at h
  obtain ⟨a1, h1, a2, h2, a3, h3, a4, h4, a5, h5, a6, h6, rfl⟩ := h
  have no : ∀ l : String, false = true → l = "" ∨ offersMove l.toUpper = false := by intro _ h; cases h
  refine ⟨ok_append (ok_append (ok_append (ok_append (ok_append (ok_rounded h1 (by decide) (no _)) (ok_rounded h2 (by decide) (no _)))
    (ok_rounded h3 (by decide) (no _))) (ok_rounded h4 (by decide) (no _)))
    (ok_outlined h5 (by decide) (by decide) (by decide) (no _))) (ok_outlined h6 (by decide) (by decide) (by decide) (no _)), ?_⟩
  simp only [«rounded»] at h1; unfold_ok h1; peel h1; subst h1
  exact ⟨3, 63, 28, 13, .blue, .white, .Add1, by simp⟩

/-- Nothing on the page is taken for the home screen: it offers no move, or has buttons for
choosing how much. -/
def NotHome (xs : List (Item Msg)) : Prop := Ok true xs ∨ (Ok false xs ∧ HasPlus xs)

theorem notHome_append {a b : List (Item Msg)} (ha : Ok true a) (hb : NotHome b) : NotHome (a ++ b) := by
  rcases hb with hb | ⟨hb, x, y, w, h, f, i, m, hm⟩
  · exact Or.inl (ok_append ha hb)
  · exact Or.inr ⟨ok_append ha.weaken hb, x, y, w, h, f, i, m, List.mem_append_right _ hm⟩

theorem notHome_amounts {a b c : List (Item Msg)} (ha : Ok false a) (hb : «amount_buttons» = .ok b) (hc : Ok false c) :
    NotHome (a ++ b ++ c) := by
  obtain ⟨hb, x, y, w, h, f, i, m, hm⟩ := ok_amount_buttons hb
  exact Or.inr ⟨ok_append (ok_append ha hb) hc, x, y, w, h, f, i, m,
    List.mem_append_left _ (List.mem_append_right _ hm)⟩

theorem notHome_choosing {st : State} {xs : List (Item Msg)} (h : «choosing» st = .ok xs) : NotHome xs := by
  simp only [«choosing»] at h
  crack h
  all_goals subst h
  all_goals first
    | (apply Or.inl; ok_solve; done)
    | (have := ok_how_much ‹_›
       refine notHome_amounts ?_ ‹_› (ok_send_button ‹_›)
       ok_solve)

theorem notHome_move_page {st : State} {xs : List (Item Msg)} (h : «move_page» st = .ok xs) : NotHome xs := by
  simp only [«move_page»] at h
  rw [bind_ok] at h; obtain ⟨_, -, h⟩ := h
  split at h
  · exact Or.inl (ok_confirmation h)
  unfold_ok h; peel h
  split at h
  · unfold_ok h; peel h; subst h
    exact notHome_append (by ok_solve) (notHome_choosing ‹_›)
  crack h
  all_goals subst h
  all_goals (apply Or.inl; ok_solve; done)

/-! ## What promises read off it -/

theorem flat_of_ok {b : Bool} {xs : List (Item Msg)} (h : Ok b xs) : ∀ it ∈ xs, Flat it := by
  intro it hi; have := h.1 it hi; cases it <;> simp_all [ItemOk, Flat]

theorem mem_labels {xs : List (Item Msg)} {l : String} (h : l ∈ labelsOf (screen xs)) (hf : ∀ it ∈ xs, Flat it) :
    (∃ x y c, Item.text x y l c ∈ xs) ∨ ∃ x y w h f i m, Item.button x y w h l f i m ∈ xs := by
  induction xs with
  | nil => simp [screen, labelsOf] at h
  | cons it rest ih =>
    have up := fun h => (ih h fun x hx => hf x (List.mem_cons_of_mem _ hx)).imp
      (fun ⟨x, y, c, hm⟩ => (⟨x, y, c, List.mem_cons_of_mem it hm⟩ : ∃ x y c, Item.text x y l c ∈ it :: rest))
      (fun ⟨x, y, w, h, f, i, m, hm⟩ => (⟨x, y, w, h, f, i, m, List.mem_cons_of_mem it hm⟩ :
        ∃ x y w h f i m, Item.button x y w h l f i m ∈ it :: rest))
    cases it <;> simp only [screen, List.map_cons, Item.toValue, labelsOf] at h
    case rect => exact up h
    case text x y s c =>
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl ⟨x, y, c, List.mem_cons_self⟩
      · exact up h
    case button x y w h' s f i m =>
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr ⟨x, y, w, h', f, i, m, List.mem_cons_self⟩
      · exact up h
    case group => exact absurd (hf _ List.mem_cons_self) id

theorem mem_paintedRects {xs : List (Item Msg)} {r : Int × Int × Int × Int}
    (h : r ∈ paintedRects (screen xs) 0 0) (hf : ∀ it ∈ xs, Flat it) :
    ∃ c, c ≠ .white ∧ Item.rect r.1 r.2.1 r.2.2.1 r.2.2.2 c ∈ xs := by
  induction xs with
  | nil => simp [screen, paintedRects] at h
  | cons it rest ih =>
    have up := fun h => (ih h fun x hx => hf x (List.mem_cons_of_mem _ hx)).imp
      fun c hc => And.intro hc.1 (List.mem_cons_of_mem it hc.2)
    cases it <;> simp only [screen, List.map_cons, Item.toValue, paintedRects] at h
    case text => exact up h
    case button => exact up h
    case rect x y w h' c =>
      rcases List.mem_append.mp h with h | h
      · have hc : c ≠ .white := by rintro rfl; simp at h
        split at h
        · cases h
        · simp only [List.mem_singleton, Int.zero_add] at h; subst h
          exact ⟨c, hc, List.mem_cons_self⟩
      · exact up h
    case group => exact absurd (hf _ List.mem_cons_self) id

theorem mem_buttonBoxes {xs : List (Item Msg)} {x y w h : Int} {l : String} {f i : Color} {m : Msg}
    (hm : Item.button x y w h l f i m ∈ xs) : (x, y, w, h, f) ∈ buttonBoxes (screen xs) 0 0 := by
  induction xs with
  | nil => cases hm
  | cons it rest ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · simp [screen, Item.toValue, buttonBoxes]
    · have := ih hm
      cases it <;> simp only [screen, List.map_cons, Item.toValue, buttonBoxes] at this ⊢ <;>
        first | exact this | exact List.mem_append_right _ this

theorem mem_labelledButtons_of {xs : List (Item Msg)} {x y w h : Int} {l : String} {f i : Color} {m : Msg}
    (hm : Item.button x y w h l f i m ∈ xs) (hl : l ≠ "") : (l.toUpper, y, h) ∈ labelledButtons (screen xs) 0 := by
  induction xs with
  | nil => cases hm
  | cons it rest ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · simp [screen, Item.toValue, labelledButtons, hl]
    · have := ih hm
      cases it <;> simp only [screen, List.map_cons, Item.toValue, labelledButtons] at this ⊢ <;>
        first | exact this | exact List.mem_append_right _ this

theorem foldl_max_le {α : Type} {g : α → Int} {k : Int} : ∀ (l : List α) (i : Int), i ≤ k → (∀ x ∈ l, g x ≤ k) →
    l.foldl (fun m x => max m (g x)) i ≤ k
  | [], _, h, _ => h
  | x :: l, i, h, hl => foldl_max_le l _ (by have := hl x List.mem_cons_self; dsimp only; omega)
      fun y hy => hl y (List.mem_cons_of_mem _ hy)

theorem le_foldl_min {α : Type} {g : α → Int} {k : Int} : ∀ (l : List α) (i : Int), k ≤ i → (∀ x ∈ l, k ≤ g x) →
    k ≤ l.foldl (fun m x => min m (g x)) i
  | [], _, h, _ => h
  | x :: l, i, h, hl => le_foldl_min l _ (by have := hl x List.mem_cons_self; dsimp only; omega)
      fun y hy => hl y (List.mem_cons_of_mem _ hy)

/-- What is painted, buttons aside, is too narrow for a graph. -/
theorem graphTops_none {s : Step} (h : ∀ r ∈ paintedRects s.screen 0 0, (33 ≤ r.1 ∧ r.1 + r.2.2.1 ≤ 53) ∨
    ∃ b ∈ buttonBoxes s.screen 0 0, r.1 < b.1 + b.2.2.1 ∧ b.1 < r.1 + r.2.2.1 ∧
      r.2.1 < b.2.1 + b.2.2.2.1 ∧ b.2.1 < r.2.1 + r.2.2.2) : graphTops s = none := by
  simp only [graphTops]
  split
  · rfl
  split
  · rfl
  rename_i hn
  refine absurd (Int.lt_of_le_of_lt (Int.sub_le_sub
    (foldl_max_le (k := 53) (g := fun r : Int × Int × Int × Int => r.1 + r.2.2.1) _ 0 (by decide) ?_)
    (le_foldl_min (k := 33) (g := fun r : Int × Int × Int × Int => r.1) _ 1000 (by decide) ?_)) (by decide)) hn <;>
  · intro r hr
    have hr : r ∈ paintedRects s.screen 0 0 ∧ ∀ b ∈ buttonBoxes s.screen 0 0,
        ¬ (r.1 < b.1 + b.2.2.1 ∧ b.1 < r.1 + r.2.2.1 ∧ r.2.1 < b.2.1 + b.2.2.2.1 ∧ b.2.1 < r.2.1 + r.2.2.2) := by
      have hr := (List.mem_append.mp hr).elim (fun h => (List.mem_filter.mp h).1) (fun h => (List.mem_filter.mp h).1)
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hr
      refine ⟨h1, fun b hb => ?_⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h2
      have := h2.1 b hb
      simpa [and_assoc] using this
    rcases h r hr.1 with h | ⟨b, hb, h⟩
    · omega
    · exact absurd h (hr.2 b hb)

theorem not_home {s : Step} {xs : List (Item Msg)} (hs : s.screen = screen xs) (h : NotHome xs) :
    graphTops s = none ∧ listedTransactions s = [] ∧ s.shows failure = false ∧
      ((labelledButtons s.screen).any (offersMove ·.1) = false ∨ (amountButtons s).isEmpty = false) := by
  have ok : Ok false xs := by
    rcases h with h | h
    · exact h.weaken
    · exact h.1
  have hf := flat_of_ok ok
  refine ⟨graphTops_none ?_, ?_, ?_, ?_⟩
  · rw [hs]
    intro r hr
    obtain ⟨c, hc, hm⟩ := mem_paintedRects hr hf
    rcases ok.2 _ _ _ _ _ hm with h | h | ⟨bx, b_y, bw, bh, l, f, i, m, hb, h⟩
    · exact absurd h hc
    · exact Or.inl h
    · exact Or.inr ⟨_, mem_buttonBoxes hb, h⟩
  · rw [listed_eq s hs]
    have : (texts xs).filterMap (rowOf (texts xs)) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro t ht
      obtain ⟨_, _, s, _, hm, e, _⟩ := mem_plainTexts ht hf
      exact rowOf_noDays (by rw [e]; exact (ok.1 _ hm).1)
    rw [this]; simp
  · simp only [Step.shows, Step.labels, hs]
    cases hc : (labelsOf (screen xs)).contains failure with
    | false => rfl
    | true =>
      rcases mem_labels (List.contains_iff_mem.mp hc) hf with ⟨_, _, _, hm⟩ | ⟨_, _, _, _, _, _, _, hm⟩
      · exact absurd rfl (ok.1 _ hm).2
      · exact absurd rfl (ok.1 _ hm).1
  · rw [hs]
    rcases h with h | ⟨_, x, y, w, h, f, i, m, hm⟩
    · left
      rw [List.any_eq_false]
      intro b hb
      obtain ⟨_, _, _, _, l, _, _, _, hm, hl, rfl⟩ := mem_labelledButtons hb hf
      rcases (h.1 _ hm).2 rfl with h | h
      · exact absurd h hl
      · simp [h]
    · right
      have hb := mem_labelledButtons_of hm (by decide)
      have ha : adds "+1".toUpper = true := by decide +kernel
      have : amountButtons s = (let bs := labelledButtons s.screen
          if bs.any (adds ·.1) then bs.filter fun (l, _, _) => adds l || l == "ALL" || l == "MAX" || l == "CLEAR"
          else []) := rfl
      rw [this, hs]
      simp only
      rw [if_pos (List.any_eq_true.mpr ⟨_, hb, ha⟩), List.isEmpty_eq_false_iff]
      intro e
      exact absurd (List.filter_eq_nil_iff.mp e _ hb) (by simp [ha])

end Bank.Proof.MovePage
