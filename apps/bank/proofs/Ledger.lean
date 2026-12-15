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

end Bank.Proof.Ledger
