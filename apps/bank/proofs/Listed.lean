import apps.bank.proofs.Text

/-! # Bank: the transactions on the home screen

What `listedTransactions` reads off the home screen is the newest few entries of the
account shown, each with how many days ago it was and its amount. -/

namespace Bank.Proof.Listed
open Sprout Sprout.Clean Sprout.Lemmas Promises.Bank Bank.Proof.Screens Bank.Proof.Text

local macro "unfold_ok" h:ident : tactic =>
  `(tactic| simp only [bind_ok, pure_ok, ok_inj, chk_ok_iff, sdiv_ok_iff, smod_ok_iff,
      exists_eq_left, exists_eq_right, and_assoc, exists_and_left, exists_and_right,
      Except.pure, pure] at $h:ident)

local macro "peel" h:ident : tactic =>
  `(tactic| repeat (first | (obtain ⟨_, _, $h:ident⟩ := ($h : ∃ _, _ ∧ _)) | (obtain ⟨_, $h:ident⟩ := ($h : _ ∧ _))))

local macro "crack" h:ident : tactic =>
  `(tactic| (unfold_ok $h:ident; peel $h:ident; repeat' (split at $h:ident <;> (try unfold_ok $h:ident) <;> peel $h:ident)))

/-! ## Texts -/

/-- A text as promises read it: its words in capitals, left, bottom and width. -/
abbrev Text := String × Int × Int × Int

def texts (xs : List (Item Msg)) : List Text := plainTexts (screen xs) 0 0

theorem texts_append (a b : List (Item Msg)) : texts (a ++ b) = texts a ++ texts b := by
  simp only [texts, screen_append, plainTexts_append]

theorem texts_one {x y : Int} {s : String} {c : Color} (h : s ≠ "") :
    texts [.text x y s c] = [(s.toUpper, x, y, (4 * s.length - 1 : Int))] := by
  simp [texts, screen, Item.toValue, plainTexts, h]

/-- What `listedTransactions` makes of one text, among all the texts on screen. -/
def rowOf (all : List Text) (t : Text) : Option (Int × Int × String) :=
  match daysBack? t.1, all.find? fun (m, mx, my, _) => my == t.2.2.1 && t.2.1 < mx && (dollarsOf? m).isSome with
  | some d, some (m, _) => some (t.2.2.1, d, m)
  | _, _ => none

theorem listed_eq (s : Step) {xs : List (Item Msg)} (h : s.screen = screen xs) :
    listedTransactions s =
      (((texts xs).filterMap (rowOf (texts xs))).mergeSort fun a b => b.1 ≤ a.1).map (·.2) := by
  simp only [listedTransactions, h]; rfl

theorem rowOf_noDays {all : List Text} {t : Text} (h : daysBack? t.1 = none) : rowOf all t = none := by
  simp [rowOf, h]

/-- What a row says: its day and amount, if it has an amount. -/
def amountOf (r : Int × String) : Option (Int × Int) := (dollarsOf? r.2).map fun n => (r.1, n)

theorem noDays_of_head {s : String} {c : Char} (h : s.toList.head? = some c) (hT : c.toUpper ≠ 'T')
    (hY : c.toUpper ≠ 'Y') (hd : c.toUpper.isDigit = false) : daysBack? s.toUpper = none := by
  refine daysBack?_none (c := c.toUpper) (toUpper_ne_of_head h (by decide) hT (by decide))
    (toUpper_ne_of_head h (by decide) hY (by decide)) ?_ hd
  rw [toUpper_toList, up, List.head?_map, h]; rfl

theorem noDays_dollars {s : String} (h : ∃ t, s = "$" ++ t ∨ s = "-$" ++ t) : daysBack? s.toUpper = none := by
  obtain ⟨t, h | h⟩ := h <;> subst h
  · exact noDays_of_head (c := '$') (head_append (by decide)) (by decide) (by decide) (by decide)
  · exact noDays_of_head (c := '-') (head_append (by decide)) (by decide) (by decide) (by decide)

theorem noDays_total : daysBack? "TOTAL".toUpper = none :=
  daysBack?_none (c := 'T') (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

/-! ## One transaction's line -/

theorem right_text_at {r y : Int} {s : String} {c : Color} {it : Item Msg}
    (h : «right_text» r y s c = .ok it) : it = .text (r - (4 * s.length - 1)) y s c := by
  simp only [«right_text», «text_width»] at h; unfold_ok h; peel h; subst h; rfl

theorem plus_upper {s : String} (h : s.toUpper = s) : ("+" ++ s).toUpper = "+" ++ s := by
  apply String.toList_inj.mp
  rw [toUpper_toList, up_append, ← toUpper_toList s, h, String.toList_append]
  congr 1

/-- The texts of one transaction's line: its day at the left and its amount to the right. -/
structure Line (y now : Int) (e : Entry) (ts : List Text) : Prop where
  at_y : ∀ t ∈ ts, t.2.2.1 = y
  reads : ∀ all, (∀ t ∈ ts, t ∈ all) → (∀ t ∈ all, t.2.2.1 = y → t ∈ ts) →
    ∃ r : Int × Int × String, ts.filterMap (rowOf all) = [r] ∧ amountOf r.2 = some (now - e.day, e.amount)

theorem line_of {y now x x' w w' : Int} {e : Entry} {l m : String} {mid : List Text}
    (hl : daysBack? l = some (now - e.day)) (hl' : dollarsOf? l = none)
    (hm : dollarsOf? m = some e.amount) (hm' : daysBack? m = none) (hx : x < x')
    (hmid : ∀ t ∈ mid, t.2.2.1 = y ∧ daysBack? t.1 = none ∧ dollarsOf? t.1 = none) :
    Line y now e ([(l, x, y, w)] ++ mid ++ [(m, x', y, w')]) := by
  refine ⟨fun t ht => ?_, fun all h1 h2 => ⟨(y, now - e.day, m), ?_, by simp [amountOf, hm]⟩⟩
  · simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with (rfl | ht) | rfl
    · rfl
    · exact (hmid t ht).1
    · rfl
  · have hmid' : mid.filterMap (rowOf all) = [] := by
      rw [List.filterMap_eq_nil_iff]
      exact fun t ht => rowOf_noDays (hmid t ht).2.1
    have hfind : ∃ z, all.find? (fun (m, mx, my, _) => my == y && x < mx && (dollarsOf? m).isSome) = some (m, z) := by
      cases hf : all.find? (fun (m, mx, my, _) => my == y && x < mx && (dollarsOf? m).isSome) with
      | none =>
        have := List.find?_eq_none.mp hf (m, x', y, w') (h1 _ (by simp))
        simp [hm, hx] at this
      | some t =>
        have hp := List.find?_some hf
        have hmem := List.mem_of_find?_eq_some hf
        obtain ⟨tm, tx, ty, tw⟩ := t
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
        obtain ⟨⟨rfl, _⟩, hd⟩ := hp
        have := h2 _ hmem rfl
        simp only [List.mem_append, List.mem_singleton] at this
        rcases this with (e | ht) | e
        · cases e; simp [hl'] at hd
        · have := (hmid _ ht).2.2; simp only at this; simp [this] at hd
        · cases e; exact ⟨_, rfl⟩
    obtain ⟨z, hz⟩ := hfind
    have a : rowOf all (l, x, y, w) = some (y, now - e.day, m) := by simp only [rowOf, hl, hz]
    have b : rowOf all (m, x', y, w') = none := rowOf_noDays hm'
    simp [List.filterMap_append, hmid', a, b]

theorem entry_row_line {y now : Int} {e : Entry} {xs : List (Item Msg)} (h : «entry_row» y e now = .ok xs)
    (h0 : e.day ≤ now) (h1 : now - 29 ≤ e.day) (ha : -3000000000 ≤ e.amount ∧ e.amount ≤ 3000000000) :
    Line y now e (texts xs) := by
  simp only [«entry_row», bind_ok] at h
  obtain ⟨l, hl, h⟩ := h
  obtain ⟨l1, l2⟩ := days_ago_reads hl h0 h1
  have l0 : l ≠ "" := by
    rintro rfl
    rw [show "".toUpper = "" by decide +kernel] at l1
    rw [show daysBack? "" = none by simp [daysBack?]] at l1
    cases l1
  -- The amount, with or without its `+`.
  have amount : ∀ (s : String) (c : Color) (it : Item Msg), «right_text» 93 y s c = .ok it →
      dollarsOf? s = some e.amount → s.toUpper = s → s.length ≤ 18 →
      (∃ c, s.toList.head? = some c ∧ c.toUpper ≠ 'T' ∧ c.toUpper ≠ 'Y' ∧ c.toUpper.isDigit = false) →
      ∀ mid : List (Item Msg), (∀ t ∈ texts mid, t.2.2.1 = y ∧ daysBack? t.1 = none ∧ dollarsOf? t.1 = none) →
      Line y now e (texts ([.text 3 y l Color.black] ++ mid ++ [it])) := by
    intro s c it hit s1 s2 s3 ⟨c', s4, s5, s6, s7⟩ mid hmid
    have s0 : s ≠ "" := by rintro rfl; simp at s4
    rw [right_text_at hit, texts_append, texts_append, texts_one l0, texts_one s0, s2]
    refine line_of l1 l2 s1 ?_ (by omega) hmid
    have := noDays_of_head s4 s5 s6 s7
    rwa [s2] at this
  have move : ∀ t ∈ texts [Item.text 33 y "MOVE" Color.blue],
      t.2.2.1 = y ∧ daysBack? t.1 = none ∧ dollarsOf? t.1 = none := by
    intro t ht
    rw [texts_one (s := "MOVE") (by decide)] at ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨rfl, noDays_of_head (c := 'M') (by decide) (by decide) (by decide) (by decide),
      show dollarsOf? "MOVE".toUpper = none by decide +kernel⟩
  have nothing : ∀ t ∈ texts [], t.2.2.1 = y ∧ daysBack? t.1 = none ∧ dollarsOf? t.1 = none := by
    intro t ht; simp [texts, screen, plainTexts] at ht
  have minus : ∀ it, (∃ s, «dollars» e.amount = .ok s ∧ «right_text» 93 y s Color.red = .ok it) →
      ∀ mid : List (Item Msg), (∀ t ∈ texts mid, t.2.2.1 = y ∧ daysBack? t.1 = none ∧ dollarsOf? t.1 = none) →
      Line y now e (texts ([.text 3 y l Color.black] ++ mid ++ [it])) := by
    rintro it ⟨s, hs, hit⟩
    obtain ⟨d1, d2, _, ⟨c, d4, d5⟩, d6⟩ := dollars_reads hs
    refine amount s _ it hit d1 d2 (by have := d6 (by omega); omega) ⟨c, d4, ?_⟩
    rcases d5 with rfl | rfl <;> decide
  have plus : ∀ it, 0 ≤ e.amount → (∃ s, «dollars» e.amount = .ok s ∧ «right_text» 93 y ("+" ++ s) Color.black = .ok it) →
      ∀ mid : List (Item Msg), (∀ t ∈ texts mid, t.2.2.1 = y ∧ daysBack? t.1 = none ∧ dollarsOf? t.1 = none) →
      Line y now e (texts ([.text 3 y l Color.black] ++ mid ++ [it])) := by
    rintro it hn ⟨s, hs, hit⟩
    obtain ⟨_, d2, d3, _, d6⟩ := dollars_reads hs
    refine amount _ _ it hit (d3 hn) (plus_upper d2) ?_ ⟨'+', head_append (by decide), by decide⟩
    have := d6 (by omega)
    rw [String.length_append]
    have : "+".length = 1 := by decide
    omega
  split at h <;> split at h <;> simp only [bind_ok, pure_ok] at h
  · obtain ⟨s, hs, it, hit, rfl⟩ := h
    exact minus it ⟨s, hs, hit⟩ _ move
  · rename_i hn
    obtain ⟨s, hs, it, hit, rfl⟩ := h
    exact plus it (by simpa using hn) ⟨s, hs, hit⟩ _ move
  · obtain ⟨s, hs, it, hit, rfl⟩ := h
    exact minus it ⟨s, hs, hit⟩ [] nothing
  · rename_i hn
    obtain ⟨s, hs, it, hit, rfl⟩ := h
    exact plus it (by simpa using hn) ⟨s, hs, hit⟩ [] nothing

/-! ## All the lines -/

/-- The lines for `es`, from `y` down. -/
inductive Lines (now : Int) : Int → List Entry → List (Item Msg) → Prop
  | nil (y : Int) : Lines now y [] []
  | cons {y : Int} {e : Entry} {es : List Entry} {a b : List (Item Msg)} :
      «entry_row» y e now = .ok a → Lines now (y - 7) es b → Lines now y (e :: es) (a ++ b)

def Within (now : Int) (e : Entry) : Prop :=
  (e.day ≤ now ∧ now - 29 ≤ e.day) ∧ -3000000000 ≤ e.amount ∧ e.amount ≤ 3000000000

theorem lines_below {now y : Int} {es : List Entry} {xs : List (Item Msg)} (h : Lines now y es xs)
    (hw : ∀ e ∈ es, Within now e) : ∀ t ∈ texts xs, t.2.2.1 ≤ y := by
  induction h with
  | nil => intro t ht; simp [texts, screen, plainTexts] at ht
  | cons ha _ ih =>
    have he := hw _ List.mem_cons_self
    intro t ht
    rw [texts_append, List.mem_append] at ht
    rcases ht with ht | ht
    · exact Int.le_of_eq ((entry_row_line ha he.1.1 he.1.2 he.2).at_y t ht)
    · have := ih (fun e hm => hw e (List.mem_cons_of_mem _ hm)) t ht; omega

/-- Reading the lines gives back the entries, if no other text is among them. -/
theorem lines_read {now y : Int} {es : List Entry} {xs : List (Item Msg)} (h : Lines now y es xs)
    (hw : ∀ e ∈ es, Within now e) (all : List Text) (h1 : ∀ t ∈ texts xs, t ∈ all)
    (h2 : ∀ t ∈ all, y - 7 * es.length < t.2.2.1 → t.2.2.1 ≤ y → t ∈ texts xs) :
    ((texts xs).filterMap (rowOf all)).filterMap (fun r => amountOf r.2) = es.map fun e => (now - e.day, e.amount) := by
  induction h with
  | nil => simp [texts, screen, plainTexts]
  | @cons y e es a b ha hb ih =>
    have he := hw _ List.mem_cons_self
    have hw' : ∀ e ∈ es, Within now e := fun e hm => hw e (List.mem_cons_of_mem _ hm)
    have line := entry_row_line ha he.1.1 he.1.2 he.2
    have low := lines_below hb hw'
    rw [texts_append] at h1 h2 ⊢
    simp only [List.length_cons] at h2
    obtain ⟨r, r1, r2⟩ := line.reads all (fun t ht => h1 t (List.mem_append_left _ ht)) (fun t ht hy => by
      rcases List.mem_append.mp (h2 t ht (by omega) (Int.le_of_eq hy)) with h | h
      · exact h
      · have := low t h; omega)
    have := ih hw' (fun t ht => h1 t (List.mem_append_right _ ht)) (fun t ht hy' hy => by
      rcases List.mem_append.mp (h2 t ht (by omega) (by omega)) with h | h
      · have := line.at_y t h; omega
      · exact h)
    rw [List.filterMap_append, List.filterMap_append, this, r1]
    simp [r2]

theorem newest_first_ok {es out : List Entry} (h : «newest_first» es = .ok out) : out = es.reverse := by
  simp only [«newest_first», bind_ok, pure_ok] at h
  obtain ⟨x, hx, rfl⟩ := h
  have := forIn_prefix (P := fun pre (s : List Entry) => s = pre.reverse) (Q := fun _ => False)
    (by intro pre e s t hs ht; rw [pure_ok] at ht; subst ht; simp [hs]) es [] [] out (by simp) hx
  simpa using this

theorem lines_loop {now : Int} {f : Entry → List (Item Msg) × Int → Except String (ForInStep (List (Item Msg) × Int))}
    (hf : ∀ e s t, f e s = .ok t → ∃ a, t = .yield (s.1 ++ a, s.2 - 7) ∧
      if 26 ≤ s.2 then «entry_row» s.2 e now = .ok a else a = []) :
    ∀ (es : List Entry) (s r : List (Item Msg) × Int), forIn es s f = .ok r →
      ∃ b, r.1 = s.1 ++ b ∧ Lines now s.2 (es.take ((s.2 - 19) / 7).toNat) b
  | [], s, r, h => by simp only [List.forIn_nil, pure_ok] at h; subst h; exact ⟨[], by simp, by simpa using Lines.nil _⟩
  | e :: es, s, r, h => by
    rw [List.forIn_cons, bind_ok] at h
    obtain ⟨t, ht, hr⟩ := h
    obtain ⟨a, rfl, ha⟩ := hf _ _ _ ht
    obtain ⟨b, hb, hl⟩ := lines_loop hf es _ _ hr
    simp only at hb hl
    refine ⟨a ++ b, by rw [hb, List.append_assoc], ?_⟩
    split at ha
    · have : ((s.2 - 19) / 7).toNat = ((s.2 - 7 - 19) / 7).toNat + 1 := by omega
      rw [this, List.take_succ_cons]
      exact .cons ha hl
    · subst ha
      have e1 : ((s.2 - 19) / 7).toNat = 0 := by omega
      have e2 : ((s.2 - 7 - 19) / 7).toNat = 0 := by omega
      rw [e2] at hl
      rw [e1]
      simp only [List.take_zero] at hl ⊢
      cases hl; exact .nil _

theorem transactions_lines {l : Ledger} {now : Int} {es : List Entry} {xs : List (Item Msg)}
    (h : «transactions» l = .ok xs) (hd : «ledger_day» l = .ok now) (he : «entries» l = .ok es) :
    ∃ b, xs = [.text 3 63 "LATEST TRANSACTIONS" Color.black] ++ b ∧ Lines now 54 (es.reverse.take 5) b := by
  have loop : ∀ (title : String) (es' : List Entry) (r : List (Item Msg) × Int),
      «newest_first» es = .ok es' →
      forIn es' ([.text 3 63 title Color.black], (54 : Int)) (fun e (s : List (Item Msg) × Int) => (do
        if decide (s.2 ≥ 26) = true then
          let d ← «ledger_day» l
          let r ← «entry_row» s.2 e d
          let y ← chk (s.2 - 7)
          pure (ForInStep.yield (s.1 ++ r, y))
        else
          let y ← chk (s.2 - 7)
          pure (ForInStep.yield (s.1, y)))) = .ok r →
      ∃ b, r.1 = [.text 3 63 title Color.black] ++ b ∧ Lines now 54 (es.reverse.take 5) b := by
    intro title es' r hn hr
    rw [← newest_first_ok hn]
    refine lines_loop (s := ([.text 3 63 title Color.black], (54 : Int))) ?_ _ _ hr
    intro e s t ht
    split at ht <;> rename_i c <;> simp only [decide_eq_true_eq] at c
    · simp only [hd, bind_ok, ok_inj, pure_ok, chk_ok_iff] at ht
      obtain ⟨_, rfl, a, ha, _, ⟨rfl, _⟩, rfl⟩ := ht
      exact ⟨a, rfl, by rw [if_pos (by omega)]; exact ha⟩
    · simp only [bind_ok, pure_ok, chk_ok_iff] at ht
      obtain ⟨_, ⟨rfl, _⟩, rfl⟩ := ht
      exact ⟨[], by simp, by rw [if_neg (by omega)]⟩
  simp only [«transactions», he, bind_ok, ok_inj, pure_ok] at h
  obtain ⟨_, rfl, es', hn, r, hr, rfl⟩ := h
  exact loop _ es' r hn hr

end Bank.Proof.Listed
