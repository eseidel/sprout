module
import all apps.bank.M.Ledger
import Sprout.Lemmas
public import apps.bank.specs.Ledger

public section
namespace Bank.Proof.Ledger
open Sprout Sprout.Clean Sprout.Lemmas Bank.Spec.Ledger

/-! ## The balance is the opening balance plus the entries -/

private def total (es : List Entry) : Int := (es.map (·.amount)).sum

private theorem sum_loop {f : Entry → Int → Except String (ForInStep Int)}
    (hf : ∀ e s t, f e s = .ok t → t = .yield (s + e.amount)) :
    ∀ (es : List Entry) (s r : Int), forIn es s f = .ok r → r = s + total es
  | [], s, r, h => by simp [pure_ok] at h; simp [total, h]
  | e :: es, s, r, h => by
    rw [List.forIn_cons, bind_ok] at h
    obtain ⟨t, ht, hr⟩ := h
    cases hf _ _ _ ht
    have := sum_loop hf es _ _ hr
    simp only [total, List.map_cons, List.sum_cons] at this ⊢
    omega

private theorem balance_eq {l : Ledger} {n : Int} (h : «balance» l = .ok n) :
    n = l.«opening» + total l.«entries» := by
  simp only [«balance», bind_ok, pure_ok] at h
  obtain ⟨r, hr, rfl⟩ := h
  refine sum_loop ?_ _ _ _ hr
  intro e s t ht
  simp only [bind_ok, chk_ok_iff, pure_ok] at ht
  grind

theorem no_ledger_status : Spec.Ledger.no_ledger_status := by
  intro s l h; simp only [«no_ledger», pure_ok] at h; subst h; rfl

private theorem blank_status {l l' : Ledger} {s : Status} (h : «blank» l s = .ok l') : l'.«status» = s := by
  simp only [«blank», «no_ledger», bind_ok, pure_ok] at h
  grind

theorem reloading_status : Spec.Ledger.reloading_status := by
  intro l l' h
  simp [«status», blank_status h, pure, Except.pure]

theorem resumed_holds : Spec.Ledger.resumed_holds := by
  intro l l' n h hn
  simp only [«resumed», pure_ok] at h
  subst h; exact hn

theorem record_holds : Spec.Ledger.record_holds := by
  intro l day a l' n h ⟨hs, hb⟩
  simp only [«record», bind_ok, pure_ok] at h
  obtain ⟨c, _, rfl⟩ := h
  refine ⟨hs, ?_⟩
  simp only [«balance», bind_ok, pure_ok] at hb ⊢
  obtain ⟨r, hr, rfl⟩ := hb
  obtain ⟨m, hm, hx⟩ := forIn_snoc (by simp only [bind_ok, pure_ok]; grind) _ _ _ _ hr
  simp only [bind_ok, chk_ok_iff, pure_ok] at hx
  exact ⟨m, hm, by grind⟩

private theorem total_append (a b : List Entry) : total (a ++ b) = total a + total b := by
  simp [total, List.sum_append]

private theorem total_one (e : Entry) : total [e] = e.amount := by simp [total]

private theorem insert_total {es out : List Entry} {e : Entry} (h : «insert» es e = .ok out) :
    total out = total es + e.amount := by
  simp only [«insert», bind_ok] at h
  obtain ⟨x, hx, h⟩ := h
  have := forIn_prefix
    (P := fun pre (s : List Entry × Bool) => total s.1 = total pre + if s.2 then e.amount else 0)
    (Q := fun _ => False)
    (by
      intro pre a s t hs ht
      split at ht <;> simp only [pure_ok] at ht <;> subst ht <;> simp_all [total] <;> omega)
    es [] _ x (by simp [total]) hx
  simp only [List.nil_append, or_false] at this
  split at h <;> simp only [pure_ok] at h <;> subst h <;> simp_all [total_append, total_one]

private theorem find_move_amount {ms ms' : List Moved} {e e' : Entry} {i s : Int} {u : Unit}
    (h : «find_move» ms e i s = .ok (u, ms', e')) : e'.amount = e.amount := by
  simp only [«find_move», bind_ok, pure_ok] at h
  obtain ⟨x, hx, h⟩ := h
  cases h
  refine forIn_inv (fun s => s.1.amount = e.amount) ms _ _ x rfl ?_ hx
  intro m _ s hs t ht
  split at ht <;> simp only [pure_ok] at ht <;> subst ht <;> exact hs

private theorem with_txn_told {l l' : Ledger} {t : Txn} (h : «with_txn» l t = .ok l') :
    l'.«opening» = l.«opening» ∧ l'.«status» = l.«status» ∧
      total l'.«entries» = total l.«entries» + t.amount := by
  simp only [«with_txn», bind_ok, pure_ok] at h
  obtain ⟨_, _, _, _, ⟨_, _, _⟩, hf, es, hi, _, _, rfl⟩ := h
  exact ⟨rfl, rfl, by rw [insert_total hi, find_move_amount hf]⟩

private theorem blank_entries {l l' : Ledger} {s : Status} (h : «blank» l s = .ok l') :
    l'.«entries» = [] := by
  simp only [«blank», «no_ledger», bind_ok, pure_ok] at h
  grind

private theorem not_blank {old l : Ledger} (h : «blank» old .Failed = .ok l) : l.«status» ≠ .Ready := by
  rw [blank_status h]; decide

private theorem read_history_told {old l : Ledger} {r : BankReply} (h : «read_history» old r = .ok l)
    (hs : l.«status» = .Ready) : r.ok = true ∧ l.«opening» + total l.«entries» = told r := by
  simp only [«read_history», bind_ok] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · exact absurd hs (not_blank h)
  rename_i hok
  simp only [bind_ok] at h
  obtain ⟨b, hb, _, _, ⟨early, m⟩, hloop, h⟩ := h
  have := forIn_prefix
    (P := fun pre (s : Option Ledger × Ledger) => s.1 = none ∧ s.2.«opening» = r.opening ∧
      total s.2.«entries» = (pre.map (·.amount)).sum)
    (Q := fun s => ∃ f, s.1 = some f ∧ f.«status» ≠ .Ready)
    (by
      intro pre t s x hp hx
      simp only [bind_ok] at hx
      obtain ⟨_, _, _, _, hx⟩ := hx
      split at hx <;> simp only [bind_ok, pure_ok] at hx <;> obtain ⟨y, hy, rfl⟩ := hx
      · exact ⟨y, rfl, not_blank hy⟩
      · have ht := with_txn_told hy
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        refine ⟨by trivial, ht.1.trans hp.2.1, ?_⟩
        rw [ht.2.2, hp.2.2]; omega)
    r.txns [] _ _ ⟨rfl, rfl, by simp [blank_entries hb, total]⟩ hloop
  rcases this with ⟨h1, h2, h3⟩ | ⟨f, h1, h2⟩
  · simp only at h1 h2 h3; subst h1
    simp only [bind_ok] at h
    obtain ⟨_, _, h⟩ := h
    split at h
    · exact absurd hs (not_blank h)
    · simp only [pure_ok] at h; subst h
      refine ⟨by simp at hok; exact hok.1.1, ?_⟩
      simp only [told, h2, h3, List.nil_append]
  · simp only at h1; subst h1
    simp only [pure_ok] at h; subst h
    exact absurd hs h2

theorem received_holds : Spec.Ledger.received_holds := by
  intro old kind reply moving l n h ⟨hs, hb⟩
  have hs' : l.«status» = .Ready := by simpa [«status», pure, Except.pure] using hs
  simp only [«received»] at h
  split at h
  · rename_i c
    simp only [pure_ok] at h; subst h
    simp at c
    exact Or.inr ⟨by simpa using c.1.2, c.2, hs, hb⟩
  split at h
  · simp only [pure_ok] at h; subst h; cases hs'
  · have := read_history_told h hs'
    exact Or.inl ⟨this.1, (balance_eq hb).trans this.2⟩

/-! ## The entries -/

theorem resumed_keeps : Spec.Ledger.resumed_keeps := by
  intro l l' h
  simp only [«resumed», pure_ok] at h
  subst h; exact ⟨rfl, rfl⟩

theorem record_adds : Spec.Ledger.record_adds := by
  intro l day a l' h
  simp only [«record», bind_ok, pure_ok] at h
  obtain ⟨c, _, rfl⟩ := h
  exact ⟨rfl, _, _, rfl, rfl, rfl⟩

/-- `forIn_prefix`, where each pass also knows where in the list it is. -/
private theorem forIn_through {α σ ε : Type} (P : List α → σ → Prop) (Q : σ → Prop)
    {f : α → σ → Except ε (ForInStep σ)} (xs : List α)
    (hstep : ∀ pre x suf s t, xs = pre ++ x :: suf → P pre s → f x s = .ok t →
      match t with | .yield b => P (pre ++ [x]) b | .done b => Q b) :
    ∀ (ys pre : List α) (init r : σ), xs = pre ++ ys → P pre init → forIn ys init f = .ok r →
      P xs r ∨ Q r
  | [], pre, init, r, e, h0, h => by
    simp [pure, Except.pure] at h; subst h; subst e; simpa using Or.inl h0
  | x :: ys, pre, init, r, e, h0, h => by
    rw [List.forIn_cons] at h
    rcases bind_ok.mp h with ⟨t, ht, hr⟩
    have hs := hstep pre x ys init t e h0 ht
    cases t with
    | done b => simp [pure, Except.pure] at hr; subst hr; exact Or.inr hs
    | yield b => exact forIn_through P Q xs hstep ys (pre ++ [x]) b r (by simp [e]) hs hr

private theorem insert_perm {es out : List Entry} {e : Entry} (h : «insert» es e = .ok out) :
    out.Perm (es ++ [e]) := by
  simp only [«insert», bind_ok] at h
  obtain ⟨x, hx, h⟩ := h
  have := forIn_prefix
    (P := fun pre (s : List Entry × Bool) => s.1.Perm (pre ++ if s.2 then [e] else []))
    (Q := fun _ => False)
    (by
      intro pre a s t hs ht
      split at ht <;> simp only [pure_ok] at ht <;> subst ht
      · rename_i c
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at c
        simp only [c.1, Bool.false_eq_true, if_false, List.append_nil] at hs
        simp only [if_true, List.append_assoc]
        exact hs.append (List.Perm.swap _ _ _)
      · simp only
        refine (hs.append_right [a]).trans ?_
        simp only [List.append_assoc]
        exact (List.perm_append_comm).append_left pre)
    es [] _ x (by simp) hx
  simp only [List.nil_append, or_false] at this
  split at h <;> simp only [pure_ok] at h <;> subst h <;> simp_all [List.perm_append_right_iff]

private theorem find_move_row {ms ms' : List Moved} {e e' : Entry} {i s : Int} {u : Unit}
    (h : «find_move» ms e i s = .ok (u, ms', e')) : row e' = row e := by
  simp only [«find_move», bind_ok, pure_ok] at h
  obtain ⟨x, hx, h⟩ := h
  cases h
  refine forIn_inv (fun s => row s.1 = row e) ms _ _ x rfl ?_ hx
  intro m _ s hs t ht
  split at ht <;> simp only [pure_ok] at ht <;> subst ht <;> exact hs

private theorem with_txn_rows {l l' : Ledger} {t : Txn} (h : «with_txn» l t = .ok l') :
    (l'.«entries».map row).Perm (l.«entries».map row ++ [(t.day, t.amount)]) := by
  simp only [«with_txn», bind_ok, pure_ok] at h
  obtain ⟨_, _, _, _, ⟨_, _, _⟩, hf, es, hi, _, _, rfl⟩ := h
  have := (insert_perm hi).map row
  rw [List.map_append, List.map_singleton, find_move_row hf] at this
  exact this

private def size (es : List Entry) : Int := (es.map fun e => (e.amount.natAbs : Int)).sum

private theorem size_nonneg : ∀ es : List Entry, 0 ≤ size es
  | [] => by simp [size]
  | e :: es => by have := size_nonneg es; simp only [size, List.map_cons, List.sum_cons] at this ⊢; omega

private theorem total_size : ∀ es : List Entry, -size es ≤ total es ∧ total es ≤ size es
  | [] => by simp [size, total]
  | e :: es => by
    have := total_size es
    simp only [size, total, List.map_cons, List.sum_cons] at this ⊢; omega

private theorem size_append (a b : List Entry) : size (a ++ b) = size a + size b := by
  simp [size, List.sum_append]

private theorem believable_iff {n : Int} {b : Bool} (h : «believable» n = .ok b) :
    b = true ↔ -9999999 ≤ n ∧ n ≤ 9999999 := by
  simp only [«believable», «biggest», bind_ok, pure_ok, chk_ok_iff] at h
  obtain ⟨_, rfl, _, ⟨rfl, _⟩, _, rfl, rfl⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

private theorem solvent_of_small {l : Ledger} {b : Bool} (h : «solvent» l = .ok b)
    (hs : (l.«opening».natAbs : Int) + size l.«entries» ≤ 9999999)
    (h0 : 0 ≤ l.«opening» + total l.«entries») : b = true := by
  simp only [«solvent», bind_ok] at h
  obtain ⟨⟨early, n⟩, hloop, h⟩ := h
  have := forIn_through (fun pre (s : Option Bool × Int) => s.1 = none ∧ s.2 = l.«opening» + total pre)
    (fun _ => False) l.«entries»
    (by
      intro pre x suf s t e hp hx
      simp only [bind_ok, chk_ok_iff] at hx
      obtain ⟨_, ⟨rfl, _⟩, c, hc, hx⟩ := hx
      have hb := believable_iff hc
      have h1 := total_size (pre ++ [x])
      have h2 := size_nonneg suf
      have h3 : size l.«entries» = size (pre ++ [x]) + size suf := by
        rw [e, ← size_append]; simp
      have h4 : total (pre ++ [x]) = total pre + x.amount := by rw [total_append, total_one]
      have : c = true := hb.mpr (by rw [hp.2]; omega)
      subst this
      simp only [Bool.not_true, Bool.false_eq_true, if_false, pure_ok] at hx
      subst hx
      refine ⟨rfl, ?_⟩
      simp only [hp.2, h4]; omega)
    l.«entries» [] _ _ rfl ⟨rfl, by simp [total]⟩ hloop
  simp only [or_false] at this
  obtain ⟨h1, h2⟩ := this
  subst h1; subst h2
  simp only [pure_ok] at h; subst h
  simpa using h0

/-- What reading a history that isn't rejected leaves. -/
private def Read (r : BankReply) (l : Ledger) (ts : List Txn) : Prop :=
  l.«status» = .Ready ∧ l.«opening» = r.opening ∧
  (l.«entries».map row).Perm (ts.map fun t => (t.day, t.amount)) ∧
  ∀ t ∈ ts, t.day ≤ r.today ∧ -9999999 ≤ t.amount ∧ t.amount ≤ 9999999

private theorem read_txn {r : BankReply} {l l' : Ledger} {pre : List Txn} {t : Txn} (h : Read r l pre)
    (hb : t.day ≤ r.today ∧ -9999999 ≤ t.amount ∧ t.amount ≤ 9999999) (ht : «with_txn» l t = .ok l') :
    Read r l' (pre ++ [t]) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨e1, e2, _⟩ := with_txn_told ht
  refine ⟨e2.trans h1, e1.trans h2, (with_txn_rows ht).trans ?_, ?_⟩
  · rw [List.map_append]; exact h3.append_right _
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h4 x hx
    · simp at hx; subst hx; exact hb

private theorem sum_perm {a b : List Int} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem read_sums {r : BankReply} {l : Ledger} (h : Read r l r.txns) :
    l.«opening» + total l.«entries» = told r ∧
    (l.«opening».natAbs : Int) + size l.«entries» =
      (r.opening.natAbs : Int) + (r.txns.map fun t => (t.amount.natAbs : Int)).sum := by
  obtain ⟨_, h2, h3, _⟩ := h
  have a := sum_perm (h3.map (·.2))
  have b := sum_perm (h3.map fun x => (x.2.natAbs : Int))
  simp only [List.map_map] at a b
  constructor
  · rw [h2]; exact congrArg (r.opening + ·) a
  · rw [h2]; exact congrArg ((r.opening.natAbs : Int) + ·) b

/-- A history is read in full or rejected, and a sound one isn't rejected. -/
private theorem read_history_read {old l : Ledger} {r : BankReply} (h : «read_history» old r = .ok l) :
    (r.ok = true ∧ Read r l r.txns) ∨ (l.«status» ≠ .Ready ∧ ¬ Sound r) := by
  simp only [«read_history», bind_ok] at h
  obtain ⟨c, hc, h⟩ := h
  have hc := believable_iff hc
  split at h
  · rename_i hbad
    refine Or.inr ⟨not_blank h, fun ⟨s1, s2, _, _, s5⟩ => ?_⟩
    have : 0 ≤ (r.txns.map fun t => (t.amount.natAbs : Int)).sum := by
      generalize r.txns = ts
      induction ts with
      | nil => simp
      | cons t ts ih => simp only [List.map_cons, List.sum_cons]; omega
    have : c = true := hc.mpr (by omega)
    simp [s1, this] at hbad; omega
  rename_i hok
  have hok : r.ok = true := by simp at hok; exact hok.1.1
  simp only [bind_ok] at h
  obtain ⟨b, hb, _, _, ⟨early, m⟩, hloop, h⟩ := h
  have := forIn_through
    (fun pre (s : Option Ledger × Ledger) => s.1 = none ∧ Read r s.2 pre)
    (fun s => ∃ f, s.1 = some f ∧ f.«status» ≠ .Ready ∧ ¬ Sound r) r.txns
    (by
      intro pre t suf s x e hp hx
      simp only [bind_ok, «window_start», chk_ok_iff] at hx
      obtain ⟨b, hb, _, ⟨rfl, _⟩, hx⟩ := hx
      have hb := believable_iff hb
      split at hx <;> simp only [bind_ok, pure_ok] at hx <;> obtain ⟨y, hy, rfl⟩ := hx
      · rename_i hbad
        refine ⟨y, rfl, not_blank hy, fun ⟨_, _, _, s4, s5⟩ => ?_⟩
        have ht := s4 t (by rw [e]; simp)
        have : (t.amount.natAbs : Int) ≤ (r.txns.map fun t => (t.amount.natAbs : Int)).sum := by
          have pos : ∀ ts : List Txn, 0 ≤ (ts.map fun t => (t.amount.natAbs : Int)).sum := by
            intro ts
            induction ts with
            | nil => simp
            | cons t ts ih => simp only [List.map_cons, List.sum_cons]; omega
          have a := pos pre; have b := pos suf
          rw [e, List.map_append, List.sum_append, List.map_cons, List.sum_cons]; omega
        have : b = true := hb.mpr (by omega)
        simp [this] at hbad; omega
      · rename_i hgood
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, Bool.not_eq_false] at hgood
        exact ⟨rfl, read_txn hp.2 ⟨by omega, hb.mp hgood.1.1⟩ hy⟩)
    r.txns [] _ _ rfl ⟨rfl, show b.«status» = _ from blank_status hb, rfl, by simp [blank_entries hb], by simp⟩ hloop
  rcases this with ⟨h1, h2⟩ | ⟨f, h1, h2⟩
  · simp only at h1 h2; subst h1
    simp only [bind_ok] at h
    obtain ⟨b, hs, h⟩ := h
    have sums := read_sums h2
    split at h
    · rename_i hb
      refine Or.inr ⟨not_blank h, fun ⟨_, _, s3, _, s5⟩ => ?_⟩
      have := solvent_of_small hs (by rw [sums.2]; exact s5) (by rw [sums.1]; exact s3)
      simp [this] at hb
    · simp only [pure_ok] at h; subst h; exact Or.inl ⟨hok, h2⟩
  · simp only at h1; subst h1
    simp only [pure_ok] at h; subst h
    exact Or.inr h2

private theorem ready_iff {l : Ledger} {s : Status} : «status» l = .ok s ↔ l.«status» = s := by
  simp [«status», pure, Except.pure]

theorem received_entries : Spec.Ledger.received_entries := by
  intro old kind reply moving l es h hs he
  have hs' := ready_iff.mp hs
  simp only [«entries», pure_ok] at he
  simp only [«received»] at h
  split at h
  · rename_i c
    simp only [pure_ok] at h; subst h
    simp at c
    exact Or.inr ⟨by simpa using c.1.2, c.2, hs, by rw [he]; rfl⟩
  split at h
  · simp only [pure_ok] at h; subst h; cases hs'
  · rcases read_history_read h with ⟨h1, _, _, h3, h4⟩ | ⟨h1, _⟩
    · subst he
      refine Or.inl ⟨h1, h3, fun e hm => ?_⟩
      have := h3.mem_iff.mp (List.mem_map_of_mem (f := row) hm)
      obtain ⟨t, ht, e'⟩ := List.mem_map.mp this
      have := h4 t ht
      simp only [row, Prod.mk.injEq] at e'
      omega
    · exact absurd hs' h1

theorem received_sound : Spec.Ledger.received_sound := by
  intro old kind reply l h hs
  simp only [«received», hs.1, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false] at h
  rcases read_history_read h with ⟨_, h1, _⟩ | ⟨_, h1⟩
  · exact ready_iff.mpr h1
  · exact absurd hs h1

theorem received_failed_watch : Spec.Ledger.received_failed_watch := by
  intro old reply moving l h hr hs
  have hs' := ready_iff.mp hs
  simp only [«received», hr, hs', decide_true, Bool.not_false, Bool.and_self, if_true, pure_ok] at h
  subst h; exact ready_iff.mpr rfl

theorem as_of_lists : Spec.Ledger.as_of_lists := by
  intro l day l' h
  simp only [«as_of», bind_ok, pure_ok] at h
  obtain ⟨x, hx, rfl⟩ := h
  have := forIn_prefix
    (P := fun pre (s : Ledger) => s.«status» = l.«status» ∧ s.«today» = day ∧
      s.«entries» = pre.filter fun e => day - 29 ≤ e.day)
    (Q := fun _ => False)
    (by
      intro pre e s t ⟨h1, h2, h3⟩ ht
      simp only [«window_start», bind_ok, chk_ok_iff] at ht
      obtain ⟨_, ⟨rfl, _⟩, ht⟩ := ht
      split at ht
      · rename_i c
        simp only [bind_ok, pure_ok] at ht
        obtain ⟨_, _, rfl⟩ := ht
        simp only [decide_eq_true_eq] at c
        refine ⟨h1, h2, ?_⟩
        simp [List.filter_append, h3, show ¬ day - 29 ≤ e.day by omega]
      · rename_i c
        simp only [pure_ok] at ht; subst ht
        simp only [decide_eq_true_eq] at c
        refine ⟨h1, h2, ?_⟩
        simp [List.filter_append, h3, show day - 29 ≤ e.day by omega])
    l.«entries» [] _ l' (by exact ⟨rfl, rfl, rfl⟩) hx
  simp only [List.nil_append, or_false] at this
  obtain ⟨h1, h2, h3⟩ := this
  exact ⟨by simp [«status», h1], by simp [«ledger_day», h2, pure, Except.pure], _, rfl,
    by simp [«entries», h3, pure, Except.pure]⟩

end Bank.Proof.Ledger
