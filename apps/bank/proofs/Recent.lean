import apps.bank.proofs.Listed
import apps.bank.proofs.MovePage
import apps.bank.proofs.History
import apps.bank.proved.Ledger

/-! # Bank: the home screen lists recent transactions

`promise_shows_recent_transactions`: when there is no doubt about either account, the home
screen lists the newest entries of the account shown (`Listed`), which are what the bank
has sent (`History`); and no other page passes for the home screen. -/

namespace Bank.Proof.Recent
open Sprout Sprout.Clean Sprout.Lemmas Promises.Bank Bank.Spec.Ledger
open Bank.Proof.Screens Bank.Proof.Text Bank.Proof.Listed Bank.Proof.History
open Bank.Proof.App (led ledger_ok Ready W)

local macro "unfold_ok" h:ident : tactic =>
  `(tactic| simp only [bind_ok, pure_ok, ok_inj, chk_ok_iff, sdiv_ok_iff, smod_ok_iff,
      exists_eq_left, exists_eq_right, and_assoc, exists_and_left, exists_and_right,
      Except.pure, pure] at $h:ident)

local macro "peel" h:ident : tactic =>
  `(tactic| repeat (first | (obtain ⟨_, _, $h:ident⟩ := ($h : ∃ _, _ ∧ _)) | (obtain ⟨_, $h:ident⟩ := ($h : _ ∧ _))))

local macro "crack" h:ident : tactic =>
  `(tactic| (unfold_ok $h:ident; peel $h:ident; repeat' (split at $h:ident <;> (try unfold_ok $h:ident) <;> peel $h:ident)))

/-! ## The state when both accounts are known -/

def BothReady (st : State) : Prop := ∀ a, Ready (led st a)

theorem any_broken_ok {st : State} {b : Bool} (hr : BothReady st) (h : «any_broken» st = .ok b) : b = false := by
  have h1 : «status» st.«checking» = .ok .Ready := hr .Checking
  have h2 : «status» st.«savings» = .ok .Ready := hr .Savings
  simp only [«any_broken», h1, h2, bind_ok, ok_inj, pure_ok] at h
  obtain ⟨_, rfl, _, rfl, rfl⟩ := h
  decide

theorem both_ready_ok {st : State} {b : Bool} (hr : BothReady st) (h : «both_ready» st = .ok b) : b = true := by
  have h1 : «status» st.«checking» = .ok .Ready := hr .Checking
  have h2 : «status» st.«savings» = .ok .Ready := hr .Savings
  simp only [«both_ready», h1, h2, bind_ok, ok_inj, pure_ok] at h
  obtain ⟨_, rfl, _, rfl, rfl⟩ := h
  decide

/-! ## The home screen above the transactions -/

/-- An item above the transactions: a text there says no day, except on the line under the
graph, where there is no amount. -/
def Over : Item Msg → Prop
  | .text _ y s _ => 66 ≤ y ∧ (daysBack? s.toUpper = none ∧ y ≠ 99 ∨ y = 99 ∧ dollarsOf? s.toUpper = none)
  | .group .. => False
  | _ => True

def AllOver (xs : List (Item Msg)) : Prop := ∀ it ∈ xs, Over it

theorem over_append {a b : List (Item Msg)} : AllOver (a ++ b) ↔ AllOver a ∧ AllOver b := by
  simp [AllOver, or_imp, forall_and]
theorem over_cons {x : Item Msg} {xs : List (Item Msg)} : AllOver (x :: xs) ↔ Over x ∧ AllOver xs := by
  simp [AllOver]
theorem over_nil : AllOver [] := by simp [AllOver]

theorem over_text {it : Item Msg} {y : Int} {s : String} {c : Color} (h : ∃ x', it = .text x' y s c)
    (hy : 66 ≤ y) (hy' : y ≠ 99) (hs : daysBack? s.toUpper = none) : Over it := by
  obtain ⟨_, rfl⟩ := h; exact ⟨hy, Or.inl ⟨hs, hy'⟩⟩

theorem over_axis {it : Item Msg} {s : String} {c : Color} (h : ∃ x', it = .text x' 99 s c)
    (hs : dollarsOf? s.toUpper = none) : Over it := by
  obtain ⟨_, rfl⟩ := h; exact ⟨by decide, Or.inr ⟨rfl, hs⟩⟩

theorem over_rounded {x y w h : Int} {l : String} {f i : Color} {m : Msg} {xs : List (Item Msg)}
    (hr : «rounded» x y w h l f i m = .ok xs) : AllOver xs := by
  intro it hit
  rcases rounded_ok hr it hit with e | ⟨_, _, _, _, _, e⟩ <;> subst e <;> trivial

theorem over_outlined {x y w h : Int} {l : String} {m : Msg} {xs : List (Item Msg)}
    (hr : «outlined» x y w h l m = .ok xs) : AllOver xs := by
  intro it hit
  rcases outlined_ok hr it hit with e | e | ⟨_, _, _, _, _, e⟩ <;> subst e <;> trivial

theorem over_bar {p : Point} {u st z r : Int} {it : Item Msg} (h : «bar» p u st z r = .ok it) : Over it := by
  simp only [«bar»] at h; unfold_ok h; peel h
  split at h <;> (unfold_ok h; peel h; subst h; trivial)

theorem noDays_name {a : Account} {s : String} (h : «account_name» a = .ok s) : daysBack? s.toUpper = none := by
  rcases account_name_ok h with rfl | rfl
  · exact noDays_of_head (c := 'C') (by decide) (by decide) (by decide) (by decide)
  · exact noDays_of_head (c := 'S') (by decide) (by decide) (by decide) (by decide)

theorem noDays_balance {l : Ledger} {s : String} (h : «balance_text» l = .ok s) : daysBack? s.toUpper = none := by
  rcases balance_text_ok h with rfl | rfl | h
  · exact noDays_of_head (c := 'L') (by decide) (by decide) (by decide) (by decide)
  · exact noDays_of_head (c := 'U') (by decide) (by decide) (by decide) (by decide)
  · exact noDays_dollars h

/-- Prove that a text says no day. -/
local macro "no_days" : tactic => `(tactic| first
  | exact noDays_total
  | (with_reducible exact noDays_dollars (dollars_ok ‹_›))
  | (with_reducible exact noDays_name ‹_›)
  | (with_reducible exact noDays_balance ‹_›)
  | exact noDays_of_head (by rfl) (by decide) (by decide) (by decide))

local macro "over_solve" : tactic => `(tactic| repeat' (first
  | exact over_nil
  | assumption
  | (rw [over_append]; constructor)
  | (rw [over_cons]; constructor)
  | (with_reducible exact over_rounded ‹_›)
  | (with_reducible exact over_outlined ‹_›)
  | (with_reducible exact over_bar ‹_›)
  | exact over_axis ⟨_, rfl⟩ (by decide +kernel)
  | ((with_reducible refine over_axis (right_text_ok ‹_›) ?_); decide +kernel)
  | (refine over_text ⟨_, rfl⟩ (by decide) (by decide) ?_; no_days)
  | ((with_reducible refine over_text (centered_ok ‹_›) ?_ ?_ ?_) <;> first | decide | no_days)
  | ((with_reducible refine over_text (right_text_ok ‹_›) ?_ ?_ ?_) <;> first | decide | no_days)
  | ((with_reducible refine over_text (centered_in_ok ‹_›) ?_ ?_ ?_) <;> first | decide | no_days)
  | exact trivial))

theorem over_heading {st : State} {xs : List (Item Msg)} (h : «heading» st = .ok xs) : AllOver xs := by
  simp only [«heading»] at h
  rw [bind_ok] at h; obtain ⟨_, -, h⟩ := h
  split at h
  · exact over_rounded h
  · unfold_ok h; peel h; subst h; over_solve

theorem over_account_card {x : Int} {st : State} {a : Account} {m : Msg} {xs : List (Item Msg)}
    (h : «account_card» x st a m = .ok xs) : AllOver xs := by
  simp only [«account_card»] at h
  rw [bind_ok] at h; obtain ⟨l, -, h⟩ := h
  split at h <;>
  · unfold_ok h; peel h; subst h; over_solve

/-- A loop whose every pass keeps what it draws above the transactions. -/
theorem over_loop {α σ : Type} (proj : σ → List (Item Msg)) {xs : List α} {init : σ}
    {f : α → σ → Except String (ForInStep σ)} {r : σ}
    (h : forIn xs init f = .ok r) (h0 : AllOver (proj init))
    (hs : ∀ x s t, AllOver (proj s) → f x s = .ok t → AllOver (proj (match t with | .done b => b | .yield b => b))) :
    AllOver (proj r) :=
  forIn_inv (fun s => AllOver (proj s)) xs init f r h0 (fun x _ s hs' t ht => hs x s t hs' ht) h

theorem over_graph {l : Ledger} {xs : List (Item Msg)} (h : «graph» l = .ok xs) : AllOver xs := by
  simp only [«graph»] at h; unfold_ok h; peel h; subst h
  have hl := over_loop (fun s : List (Item Msg) × Point => s.1) ‹forIn _ _ _ = _› (by over_solve) (by
    intro x s t hs ht
    split at ht <;> (unfold_ok ht; peel ht; subst ht; simp only; first
      | exact over_append.mpr ⟨hs, over_cons.mpr ⟨over_bar ‹_›, over_nil⟩⟩ | exact hs))
  over_solve

theorem over_overview {st : State} {xs : List (Item Msg)} (h : «overview» st = .ok xs) : AllOver xs := by
  simp only [«overview»] at h
  rw [bind_ok] at h; obtain ⟨_, -, h⟩ := h
  split at h
  · unfold_ok h; peel h; subst h; over_solve
  · unfold_ok h; peel h
    split at h
    · unfold_ok h; peel h; subst h; over_solve
    · unfold_ok h; peel h; subst h
      have := over_graph ‹_›
      over_solve

theorem text_at {x y : Int} {s : String} {c : Color} :
    ∀ t ∈ texts [Item.text x y s c], t.1 = s.toUpper ∧ t.2.2.1 = y := by
  intro t ht
  by_cases h0 : s = ""
  · simp [texts, screen, Item.toValue, plainTexts, h0] at ht
  · rw [texts_one h0] at ht; simp only [List.mem_singleton] at ht; subst ht; exact ⟨rfl, rfl⟩

theorem texts_rounded {x y w h : Int} {l : String} {f i : Color} {m : Msg} {xs : List (Item Msg)}
    (hr : «rounded» x y w h l f i m = .ok xs) : texts xs = [] := by
  simp only [«rounded»] at hr; unfold_ok hr; peel hr; subst hr
  simp [texts, screen, Item.toValue, plainTexts]

/-- Below the transactions there is only a button, and perhaps which way money moved. -/
theorem texts_move_bar {st : State} {xs : List (Item Msg)} (hr : BothReady st) (h : «move_bar» st = .ok xs) :
    ∀ t ∈ texts xs, t.2.2.1 ≤ 18 ∧ daysBack? t.1 = none := by
  have key : ∀ {l : String} {f i : Color} {m : Msg}, «rounded» 3 2 90 13 l f i m = .ok xs →
      ∀ t ∈ texts xs, t.2.2.1 ≤ 18 ∧ daysBack? t.1 = none := by
    intro l f i m h t ht
    rw [texts_rounded h] at ht; cases ht
  simp only [«move_bar», bind_ok] at h
  obtain ⟨_, -, h⟩ := h
  split at h
  · simp only [bind_ok] at h; obtain ⟨_, -, _, -, h⟩ := h; exact key h
  simp only [bind_ok] at h; obtain ⟨_, -, h⟩ := h
  split at h
  · simp only [bind_ok, pure_ok] at h
    obtain ⟨_, -, n, hn, _, -, _, -, it, hit, _, -, _, -, r, hb, rfl⟩ := h
    obtain ⟨x, rfl⟩ := centered_ok hit
    intro t ht
    rw [texts_append, texts_rounded hb, List.append_nil] at ht
    rw [(text_at t ht).1, (text_at t ht).2]
    refine ⟨Int.le_refl _, ?_⟩
    rcases account_name_ok hn with rfl | rfl
    · exact noDays_of_head (c := 'C') (head_append (head_append (by decide))) (by decide) (by decide) (by decide)
    · exact noDays_of_head (c := 'S') (head_append (head_append (by decide))) (by decide) (by decide) (by decide)
  simp only [bind_ok] at h; obtain ⟨_, -, h⟩ := h
  split at h
  · exact key h
  simp only [bind_ok] at h; obtain ⟨b, hb, h⟩ := h
  rw [both_ready_ok hr hb, if_pos rfl] at h
  exact key h

theorem over_texts {xs : List (Item Msg)} (h : AllOver xs) : ∀ t ∈ texts xs,
    66 ≤ t.2.2.1 ∧ (daysBack? t.1 = none ∧ t.2.2.1 ≠ 99 ∨ t.2.2.1 = 99 ∧ dollarsOf? t.1 = none) := by
  intro t ht
  have hf : ∀ it ∈ xs, Flat it := fun it hi => by have := h it hi; cases it <;> simp_all [Over, Flat]
  obtain ⟨x, y, s, c, hm, e1, e2⟩ := mem_plainTexts ht hf
  rw [e1, e2]; exact h _ hm

/-- No text above the transactions is read as one. -/
theorem top_rows {top : List (Item Msg)} {low : List Text} (h1 : AllOver top) (h2 : ∀ t ∈ low, t.2.2.1 ≤ 63) :
    (texts top).filterMap (rowOf (texts top ++ low)) = [] := by
  have hover := over_texts h1
  rw [List.filterMap_eq_nil_iff]
  intro t ht
  obtain ⟨_, ⟨h, _⟩ | ⟨h99, _⟩⟩ := hover t ht
  · exact rowOf_noDays h
  · have : (texts top ++ low).find? (fun (m, mx, my, _) => my == t.2.2.1 && t.2.1 < mx && (dollarsOf? m).isSome) = none := by
      rw [List.find?_eq_none]
      intro u hu hp
      simp only [h99, Bool.and_eq_true, beq_iff_eq] at hp
      rcases List.mem_append.mp hu with hu | hu
      · obtain ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ := hover u hu
        · exact h hp.1.1
        · rw [h] at hp; simp at hp
      · have := h2 u hu; have : u.2.2.1 = 99 := hp.1.1; omega
    simp only [rowOf, this]
    cases daysBack? t.1 <;> rfl

theorem rows_one {x y : Int} {s : String} {c : Color} (all : List Text) (h : daysBack? s.toUpper = none) :
    (texts [Item.text x y s c]).filterMap (rowOf all) = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro t ht
  exact rowOf_noDays (by rw [(text_at t ht).1]; exact h)

theorem rows_none {ts : List Text} (all : List Text) (h : ∀ t ∈ ts, daysBack? t.1 = none) :
    ts.filterMap (rowOf all) = [] := by
  rw [List.filterMap_eq_nil_iff]
  exact fun t ht => rowOf_noDays (h t ht)

/-- The transactions read off the home screen, if the account shown has some. -/
theorem home_rows {top : List (Item Msg)} {title : String} {now : Int} {es : List Entry}
    {b : List (Item Msg)} {low : List Text} (h1 : AllOver top) (h2 : ∀ t ∈ low, t.2.2.1 ≤ 18 ∧ daysBack? t.1 = none)
    (ht : daysBack? title.toUpper = none) (hl : Lines now 54 es b) (hw : ∀ e ∈ es, Within now e)
    (h5 : es.length ≤ 5) :
    let ts := texts top ++ (texts [.text 3 63 title Color.black] ++ (texts b ++ low))
    (ts.filterMap (rowOf ts)).filterMap (fun r => amountOf r.2) = es.map fun e => (now - e.day, e.amount) := by
  have hover := over_texts h1
  have hlow := lines_below hl hw
  have htop := top_rows (low := texts [.text 3 63 title Color.black] ++ (texts b ++ low)) h1 (by
    intro t ht'
    simp only [List.mem_append] at ht'
    rcases ht' with h | h | h
    · exact Int.le_of_eq (text_at t h).2
    · have := hlow t h; omega
    · have := (h2 t h).1; omega)
  simp only [List.filterMap_append] at htop ⊢
  rw [htop, rows_one _ ht, rows_none _ (fun t h => (h2 t h).2)]
  simp only [List.filterMap_nil, List.nil_append, List.append_nil]
  refine lines_read hl hw _ (fun t ht' => by simp [ht']) fun t ht' hy' hy => ?_
  simp only [List.mem_append] at ht'
  rcases ht' with h | h | h | h
  · have := (hover t h).1; omega
  · have := (text_at t h).2; omega
  · exact h
  · have := (h2 t h).1; omega

/-- None are read if there are none. -/
theorem home_no_rows {top : List (Item Msg)} {x1 x2 : Int} {c1 c2 : Color} {low : List Text} (h1 : AllOver top)
    (h2 : ∀ t ∈ low, t.2.2.1 ≤ 18 ∧ daysBack? t.1 = none) :
    let ts := texts top ++ (texts [.text x1 49 "NO TRANSACTIONS" c1] ++ (texts [.text x2 40 "IN THE LAST 30 DAYS" c2] ++ low))
    ts.filterMap (rowOf ts) = [] := by
  have htop := top_rows
    (low := texts [.text x1 49 "NO TRANSACTIONS" c1] ++ (texts [.text x2 40 "IN THE LAST 30 DAYS" c2] ++ low)) h1 (by
    intro t ht'
    simp only [List.mem_append] at ht'
    rcases ht' with h | h | h
    · have := (text_at t h).2; omega
    · have := (text_at t h).2; omega
    · have := (h2 t h).1; omega)
  simp only [List.filterMap_append] at htop ⊢
  rw [htop, rows_one _ (noDays_of_head (c := 'N') (by decide) (by decide) (by decide) (by decide)),
    rows_one _ (noDays_of_head (c := 'I') (by decide) (by decide) (by decide) (by decide)),
    rows_none _ (fun t h => (h2 t h).2)]
  rfl

/-! ## What counts as enough -/

/-- What the promise asks of the transactions on screen, for one list of changes. -/
def enough (rows ts : List (Int × Int)) : Bool :=
  decide (min 2 ts.length ≤ rows.length) && rows.all fun r => decide (rows.count r ≤ ts.count r)

theorem enough_of_newest {rows ts all : List (Int × Int)} (h : all.Perm ts) (hr : rows.Perm (all.reverse.take 5)) :
    enough rows ts = true := by
  have hp : all.reverse.Perm ts := (List.reverse_perm all).trans h
  simp only [enough, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨?_, fun r _ => ?_⟩
  · rw [hr.length_eq, List.length_take, ← hp.length_eq]; omega
  · rw [hr.count_eq, ← hp.count_eq]
    exact (List.take_sublist _ _).count_le _

theorem mem_recentChanges {tr : Trace} {a : Account} {o : Int} {ts : List (Int × Int)}
    (h : knownChanges tr a.toValue = some (o, ts)) :
    ((ts.map fun (d, n) => (latestDay tr - d, n)).filter fun (d, _) => 0 ≤ d && d ≤ 29).mergeSort
      (fun a b => a.1 ≤ b.1) ∈ recentChanges tr := by
  simp only [recentChanges, List.mem_filterMap]
  refine ⟨some ts, ?_, rfl⟩
  cases a
  · have h : knownChanges tr checking = some (o, ts) := h
    simp [h]
  · have h : knownChanges tr savings = some (o, ts) := h
    simp [h]

/-- The home page, when both accounts are known. -/
theorem home_enough {tr : Trace} {w : W} (h : Hist tr w) (hr : BothReady w.st) {items : List (Item Msg)}
    (hp : w.st.«page» = .Home) (hv : «view» w.st = .ok items) (hs : tr.now.screen = screen items) :
    (recentChanges tr).any (enough ((listedTransactions tr.now).filterMap amountOf)) = true := by
  simp only [«view», bind_ok] at hv
  obtain ⟨b, hb, _, _, hv⟩ := hv
  rw [any_broken_ok hr hb] at hv
  simp only [Bool.false_and, Bool.false_eq_true, if_false, hp, show decide (Page.Home = Page.Move) = false from rfl,
    bind_ok, pure_ok] at hv
  obtain ⟨p1, h1, p2, h2, p3, h3, p4, h4, l, hl, p5, h5, p6, h6, rfl⟩ := hv
  have top : AllOver (p1 ++ p2 ++ p3 ++ p4) := by
    have := over_heading h1; have := over_overview h2
    have := over_account_card h3; have := over_account_card h4
    over_solve
  have bottom := texts_move_bar hr h6
  simp only [«recent», bind_ok] at hl
  obtain ⟨l₀, hl₀, hl⟩ := hl
  have hl₀ := ledger_ok hl₀
  subst hl₀
  obtain ⟨a1, a2, es, a3, a4⟩ := Proved.Ledger.as_of_lists _ _ _ hl
  obtain ⟨o, ts, k1, k2, k3⟩ := h.lists w.st.«shown» (hr _) es a3
  have hrows : ((listedTransactions tr.now).filterMap amountOf).Perm
      (((es.filter fun e => w.st.«today» - 29 ≤ e.day).map fun e => (w.st.«today» - e.day, e.amount)).reverse.take 5) := by
    rw [listed_eq tr.now hs, List.filterMap_map]
    refine ((List.mergeSort_perm _ _).filterMap _).trans ?_
    rw [← List.map_reverse, ← List.map_take]
    simp only [«details», a1, show «status» (led w.st w.st.«shown») = .ok .Ready from hr _, a4, bind_ok, ok_inj] at h5
    obtain ⟨_, rfl, h5⟩ := h5
    rw [if_neg (by decide)] at h5
    simp only [bind_ok, ok_inj] at h5
    obtain ⟨_, rfl, h5⟩ := h5
    split at h5
    · rename_i hnil
      have hnil : es.filter (fun e => w.st.«today» - 29 ≤ e.day) = [] := by simpa using hnil
      rw [hnil]
      simp only [bind_ok, pure_ok] at h5
      obtain ⟨t1, ht1, t2, ht2, rfl⟩ := h5
      obtain ⟨x1, rfl⟩ := centered_ok ht1
      obtain ⟨x2, rfl⟩ := centered_ok ht2
      have := home_no_rows (x1 := x1) (x2 := x2) (c1 := Color.black) (c2 := Color.black) top bottom
      have e : texts (p1 ++ p2 ++ p3 ++ p4 ++ [.text x1 49 "NO TRANSACTIONS" Color.black,
          .text x2 40 "IN THE LAST 30 DAYS" Color.black] ++ p6) = texts (p1 ++ p2 ++ p3 ++ p4) ++
          (texts [.text x1 49 "NO TRANSACTIONS" Color.black] ++ (texts [.text x2 40 "IN THE LAST 30 DAYS" Color.black] ++ texts p6)) := by
        rw [← texts_append, ← texts_append, ← texts_append]; simp
      rw [e, this]; simp
    · obtain ⟨b, rfl, t2⟩ := transactions_lines h5 a2 a4
      have e : texts (p1 ++ p2 ++ p3 ++ p4 ++ ([.text 3 63 "LATEST TRANSACTIONS" Color.black] ++ b) ++ p6) =
          texts (p1 ++ p2 ++ p3 ++ p4) ++ (texts [.text 3 63 "LATEST TRANSACTIONS" Color.black] ++ (texts b ++ texts p6)) := by
        rw [← texts_append, ← texts_append, ← texts_append]; simp
      rw [e, ← home_rows top bottom (noDays_of_head (s := "LATEST TRANSACTIONS") (c := 'L') (by decide) (by decide) (by decide) (by decide)) t2 (fun e he => by
        have he := List.mem_reverse.mp (List.mem_of_mem_take he)
        obtain ⟨hm, hd⟩ := List.mem_filter.mp he
        have := k3 e hm
        simp only [decide_eq_true_eq] at hd
        exact ⟨by omega, this.2⟩) (by rw [List.length_take]; omega)]
      exact List.Perm.refl _
  rw [List.any_eq_true]
  refine ⟨_, mem_recentChanges k1, enough_of_newest ?_ hrows⟩
  refine List.Perm.trans ?_ (List.mergeSort_perm _ _).symm
  rw [← h.day]
  have := (k2.map fun (x : Int × Int) => (w.st.«today» - x.1, x.2)).filter fun (x : Int × Int) => 0 ≤ x.1 && x.1 ≤ 29
  refine List.Perm.trans (List.Perm.of_eq ?_) this
  rw [List.map_map, List.filter_map]
  congr 1
  refine List.filter_congr fun e he => ?_
  have := k3 e he
  rw [Bool.eq_iff_iff]
  simp [row]
  exact ⟨fun _ => ⟨this.1, decide_eq_true (by omega)⟩, fun h => by have := of_decide_eq_true h.2; omega⟩

/-! ## The promise -/

theorem home_of_isHome {tr : Trace} {w : W} (h : Hist tr w) (hr : BothReady w.st) {items : List (Item Msg)}
    (hv : «view» w.st = .ok items) (hs : tr.now.screen = screen items) (hh : isHome tr = true) :
    w.st.«page» = .Home := by
  cases hp : w.st.«page» with
  | Home => rfl
  | Move =>
    simp only [«view», bind_ok] at hv
    obtain ⟨b, hb, _, _, hv⟩ := hv
    rw [any_broken_ok hr hb] at hv
    simp only [Bool.false_and, Bool.false_eq_true, if_false, hp, decide_true, if_true] at hv
    obtain ⟨h1, h2, h3, h4⟩ := MovePage.not_home hs (MovePage.notHome_move_page hv)
    simp only [isHome, h1, h2, show tr.now.shows "FAILED TO LOAD ACCOUNT" = false from h3, Option.isSome_none,
      List.isEmpty_nil, Bool.not_true, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true] at hh
    rcases hh with hh | hh
    · have := h.home fun s hm p l hd => by
        have := List.all_eq_true.mp hh s hm
        rw [hd] at this; cases this
      rw [hp] at this; cases this
    · rcases h4 with h4 | h4
      · rw [h4] at hh; exact absurd hh.1.1 (by decide)
      · rw [h4] at hh; exact absurd hh.2 (by decide)

theorem promise_shows_recent_transactions : Bank.model.Keeps showsRecentTransactions := by
  intro tr w hrun
  have h := hist_run hrun
  obtain ⟨items, hv, hs⟩ := Model.Run.screen _ hrun
  show (!(isHome tr && accounts.all (isCertain tr)) ||
    (recentChanges tr).any (enough ((listedTransactions tr.now).filterMap amountOf))) = true
  cases hc : isHome tr && accounts.all (isCertain tr) with
  | false => rfl
  | true =>
    simp only [Bool.and_eq_true, accounts, List.all_cons, List.all_nil, Bool.and_true] at hc
    obtain ⟨hh, h1, h2⟩ := hc
    have hr : BothReady w.st := by
      intro a; cases a
      · exact h.certain .Checking h1
      · exact h.certain .Savings h2
    rw [home_enough h hr (home_of_isHome h hr hv hs hh) hv hs]; rfl

end Bank.Proof.Recent
