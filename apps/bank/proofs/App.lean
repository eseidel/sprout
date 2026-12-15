module
public import apps.bank.Model
public import apps.bank.Promises
import apps.bank.proved.Ledger
import apps.bank.proved.Transfer
import Sprout.Lemmas

/-! # Bank: proofs of its promises, from what its modules promise

Nothing here can see inside `ledger.sprout` or `transfer.sprout`: only their specs. -/

public section
namespace Bank.Proof.App
open Sprout Sprout.Clean Sprout.Lemmas Promises.Bank Bank.Spec.Ledger Bank.Spec.Transfer

/-! ## The state, and what each event does to the money -/

private def led (st : State) : Account → Ledger
  | .Checking => st.«checking»
  | .Savings => st.«savings»

private theorem ledger_ok {st : State} {a : Account} {l : Ledger} (h : «ledger» st a = .ok l) : l = led st a := by
  cases a <;> simp [«ledger», pure_ok] at h <;> simp [led, h]

private theorem set_ledger_ok {st st' : State} {a : Account} {l : Ledger} {u : Unit}
    (h : «set_ledger» st a l = .ok (u, st')) :
    led st' a = l ∧ (∀ b, b ≠ a → led st' b = led st b) ∧ st'.«move» = st.«move» := by
  cases a <;> simp [«set_ledger», pure_ok] at h <;> obtain ⟨_, rfl⟩ := h <;>
    refine ⟨rfl, ?_, rfl⟩ <;> intro b hb <;> cases b <;> simp_all [led]

/-- No balance is known after that wasn't before, or is different. -/
private def Same (st st' : State) : Prop := ∀ a n, Holds (led st' a) n → Holds (led st a) n

private theorem Same.trans {a b c : State} (h : Same a b) (k : Same b c) : Same a c :=
  fun x n hn => h x n (k x n hn)

/-- Only requests for news, no transfers. -/
private def News (qs : List BankRequest) : Prop := ∀ q ∈ qs, q.kind ≠ .Transfer

private theorem news_snoc {qs : List BankRequest} {q : BankRequest} (h : News qs) (hq : q.kind ≠ .Transfer) :
    News (qs ++ [q]) := by
  intro x hx; rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · simp at hx; subst hx; exact hq

private theorem history_of_ok {a : Account} {q : BankRequest} (h : «history_of» a = .ok q) : q.kind ≠ .Transfer := by
  simp only [«history_of», pure_ok] at h; subst h; intro h; cases h

/-- Both loops over the accounts replace some ledgers with ones that know no more, and ask
for their histories. -/
private def Quiet (st : State) (s : State × Ctx) : Prop :=
  Same st s.1 ∧ s.1.«move» = st.«move» ∧ News s.2.«bank»

private theorem quiet_set {st : State} {s : State × Ctx} {a : Account} {l : Ledger} {x : Unit × State}
    {q : BankRequest} (hs : Quiet st s) (hl : ∀ n, Holds l n → Holds (led s.1 a) n)
    (hx : «set_ledger» s.1 a l = .ok x) (hq : «history_of» a = .ok q) :
    Quiet st (x.2, { «bank» := s.2.«bank» ++ [q] }) := by
  obtain ⟨h1, h2, h3⟩ := set_ledger_ok (u := x.1) (st' := x.2) hx
  refine ⟨hs.1.trans ?_, h3.trans hs.2.1, news_snoc hs.2.2 (history_of_ok hq)⟩
  intro b n hn
  by_cases hb : b = a
  · subst hb; rw [h1] at hn; exact hl n hn
  · rwa [h2 b hb] at hn

private theorem resume_ok {st st' : State} {ctx ctx' : Ctx} {u : Unit}
    (h : «resume» st ctx = .ok (u, st', ctx')) (hn : News ctx.«bank») : Quiet st (st', ctx') := by
  simp only [«resume», bind_ok, pure_ok] at h
  obtain ⟨x, hx, h⟩ := h
  cases h
  refine forIn_inv (Quiet st) _ _ _ x ⟨fun _ _ h => h, rfl, hn⟩ ?_ hx
  intro a _ s hs t ht
  simp only [bind_ok] at ht
  obtain ⟨l, hl, _, _, ht⟩ := ht
  have hl := ledger_ok hl
  split at ht
  · simp only [bind_ok, pure_ok] at ht
    obtain ⟨l', hl', x, hx, q, hq, rfl⟩ := ht
    exact quiet_set hs (fun n hn => hl ▸ Proved.Ledger.resumed_holds _ _ n hl' hn) hx hq
  · simp only [pure_ok] at ht; subst ht; exact hs

private theorem retry_ok {st st' : State} {ctx ctx' : Ctx} {u : Unit}
    (h : «retry» st ctx = .ok (u, st', ctx')) (hn : News ctx.«bank») : Quiet st (st', ctx') := by
  simp only [«retry», bind_ok] at h
  obtain ⟨x, hx, _, _, h⟩ := h
  have hq : Quiet st x := by
    refine forIn_inv (Quiet st) _ _ _ x ⟨fun _ _ h => h, rfl, hn⟩ ?_ hx
    intro a _ s hs t ht
    simp only [bind_ok] at ht
    obtain ⟨l, hl, _, _, ht⟩ := ht
    have hl := ledger_ok hl
    split at ht
    · simp only [bind_ok, pure_ok] at ht
      obtain ⟨l', hl', x, hx, q, hq, rfl⟩ := ht
      refine quiet_set hs (fun n hn => ?_) hx hq
      have := hn.1
      rw [Proved.Ledger.reloading_status _ _ hl'] at this; cases this
    · simp only [pure_ok] at ht; subst ht; exact hs
  split at h
  · simp only [bind_ok, pure_ok] at h
    obtain ⟨y, hy, h⟩ := h
    cases h
    have := resume_ok (u := y.1) (st' := y.2.1) (ctx' := y.2.2) hy hq.2.2
    exact ⟨hq.1.trans this.1, this.2.1.trans hq.2.1, this.2.2⟩
  · simp only [pure_ok] at h; cases h; exact hq

private theorem held_ok {st : State} {a : Account} {n : Int} (h : «held» st a = .ok n) :
    n = 0 ∨ Holds (led st a) n := by
  simp only [«held», «both_ready», bind_ok, pure_ok] at h
  obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, h⟩ := h
  split at h
  · rename_i c
    simp only [bind_ok] at h
    obtain ⟨l, hl, hb⟩ := h
    simp at c
    obtain ⟨rfl, rfl⟩ := c
    rw [ledger_ok hl] at hb
    exact Or.inr ⟨by cases a <;> assumption, hb⟩
  · simp only [pure_ok] at h; exact Or.inl h

open Proved.Transfer in
private theorem choose_ok {st : State} {m : Msg} {t : Transfer} (h : «choose» st m = .ok t) :
    Sending t ↔ Sending st.«move» := by
  simp only [«choose»] at h
  split at h
  · exact opened_stage _ _ _ h
  split at h
  · exact finished_stage _ _ h
  split at h
  · exact again_stage _ _ h
  split at h
  · simp only [bind_ok] at h
    obtain ⟨_, _, _, _, _, _, h⟩ := h
    exact swapped_stage _ _ _ h
  simp only [bind_ok, «choose_amount»] at h
  obtain ⟨_, _, _, _, h⟩ := h
  repeat' split at h
  all_goals first
    | exact with_more_stage _ _ _ _ h
    | exact with_all_stage _ _ _ h
    | exact with_none_stage _ _ h
    | (simp only [pure_ok] at h; subst h; rfl)

/-- The one way money is sent: one transfer, with none under way, of no more than its
source is known to hold. -/
private def Sends (st st' : State) (qs : List BankRequest) : Prop :=
  ∃ q n, qs = [q] ∧ q.kind = .Transfer ∧ q.to ≠ q.account ∧ ¬ Sending st.«move» ∧ Sending st'.«move» ∧
    0 < q.amount ∧ q.amount ≤ n ∧ Holds (led st q.account) n

private theorem update_ok {st st' : State} {m : Msg} {ctx' : Ctx}
    (h : «update» st m ⟨[]⟩ = .ok (st', ctx')) :
    Same st st' ∧ ((News ctx'.«bank» ∧ (Sending st'.«move» ↔ Sending st.«move»)) ∨ Sends st st' ctx'.«bank») := by
  have none : News ([] : List BankRequest) := by intro q hq; cases hq
  simp only [«update»] at h
  split at h
  · simp only [bind_ok, pure_ok] at h
    obtain ⟨x, hx, h⟩ := h
    cases h
    have := retry_ok (u := x.1) (st' := x.2.1) (ctx' := x.2.2) hx none
    exact ⟨this.1, Or.inl ⟨this.2.2, by rw [this.2.1]⟩⟩
  split at h
  · simp only [bind_ok, pure_ok, «send»] at h
    obtain ⟨x, ⟨a, ha, n, hn, b, hb, hx⟩, h⟩ := h
    cases h
    split at hx
    · rename_i c
      subst c
      simp only [bind_ok, pure_ok] at hx
      obtain ⟨q, hq, t, ht, rfl⟩ := hx
      obtain ⟨hidle, k, hk, hpos, hle⟩ := Proved.Transfer.can_send_means _ _ hb
      obtain ⟨h1, h2, h3, h4⟩ := Proved.Transfer.order_means _ _ hq
      rw [ha] at h2; cases h2
      rw [hk] at h3; cases h3
      refine ⟨fun b n h => by cases b <;> exact h, Or.inr ⟨q, n, rfl, h1, h4, hidle, Proved.Transfer.sent_sending _ _ ht, hpos, hle, ?_⟩⟩
      rcases held_ok hn with rfl | h
      · omega
      · exact h
    · simp only [pure_ok] at hx; subst hx
      exact ⟨fun _ _ h => h, Or.inl ⟨none, Iff.rfl⟩⟩
  · simp only [bind_ok, pure_ok] at h
    obtain ⟨g, hg, t, ht, h⟩ := h
    cases h
    have e : g.«checking» = st.«checking» ∧ g.«savings» = st.«savings» := by
      simp only [«go»] at hg
      repeat' split at hg
      all_goals (simp only [pure_ok] at hg; subst hg; exact ⟨rfl, rfl⟩)
    refine ⟨fun b n h => ?_, Or.inl ⟨none, choose_ok ht⟩⟩
    cases b
    · simpa only [led, e.1] using h
    · simpa only [led, e.2] using h

/-- The bank answers a request for news. -/
private theorem news_ok {st st' : State} {req : BankRequest} {r : BankReply} {ctx' : Ctx}
    (hk : req.kind ≠ .Transfer) (h : «on_bank» st req r ⟨[]⟩ = .ok (st', ctx')) :
    News ctx'.«bank» ∧ st'.«move» = st.«move» ∧
    (∀ a, a ≠ req.account → led st' a = led st a) ∧
    ∀ n, Holds (led st' req.account) n →
      (r.ok = true ∧ n = told r) ∨ (r.ok = false ∧ req.kind = .Watch ∧ Holds (led st req.account) n) := by
  have none : News ([] : List BankRequest) := by intro q hq; cases hq
  simp only [«on_bank», decide_eq_true hk, if_true, bind_ok] at h
  obtain ⟨l₀, hl₀, _, _, l, hl, x, hx, _, _, _, _, h⟩ := h
  have hl₀ := ledger_ok hl₀
  subst hl₀
  obtain ⟨h1, h2, h3⟩ := set_ledger_ok (u := x.1) (st' := x.2) hx
  have key : st' = x.2 ∧ News ctx'.«bank» := by
    split at h
    · simp only [bind_ok, pure_ok] at h
      obtain ⟨_, _, q, hq, h⟩ := h
      cases h
      refine ⟨rfl, news_snoc none ?_⟩
      simp only [«watch», pure_ok] at hq; subst hq; intro h; cases h
    · simp only [pure_ok] at h; cases h; exact ⟨rfl, none⟩
  obtain ⟨rfl, hn⟩ := key
  refine ⟨hn, h3, h2, fun n hh => ?_⟩
  rw [h1] at hh
  exact Proved.Ledger.received_holds _ _ _ _ _ _ hl hh

/-- The bank answers a transfer. -/
private theorem transfer_ok {st st' : State} {req : BankRequest} {r : BankReply} {ctx' : Ctx}
    (hk : req.kind = .Transfer) (hne : req.to ≠ req.account)
    (h : «on_bank» st req r ⟨[]⟩ = .ok (st', ctx')) :
    News ctx'.«bank» ∧ ¬ Sending st'.«move» ∧
    (r.ok = false → Same st st') ∧
    (r.ok = true → (∀ n, Holds (led st' req.account) n → Holds (led st req.account) (n + req.amount)) ∧
      (∀ n, Holds (led st' req.to) n → Holds (led st req.to) (n - req.amount))) := by
  have none : News ([] : List BankRequest) := by intro q hq; cases hq
  simp only [«on_bank», hk] at h
  split at h
  · rename_i c; simp at c
  split at h
  · rename_i hok
    simp only [bind_ok, pure_ok, chk_ok_iff] at h
    obtain ⟨_, _, l₁, hl₁, _, ⟨rfl, _⟩, m₁, hm₁, x, hx, l₂, hl₂, m₂, hm₂, y, hy, t, ht, z, hz, h⟩ := h
    cases h
    have hl₁ := ledger_ok hl₁
    have hl₂ := ledger_ok hl₂
    obtain ⟨a1, a2, _⟩ := set_ledger_ok (u := x.1) (st' := x.2) hx
    obtain ⟨b1, b2, _⟩ := set_ledger_ok (u := y.1) (st' := y.2) hy
    have q := resume_ok (u := z.1) (st' := z.2.1) (ctx' := z.2.2) hz none
    have e : ∀ a, led { y.2 with «move» := t } a = led y.2 a := by intro a; cases a <;> rfl
    refine ⟨q.2.2, ?_, (by intro h; simp [h] at hok), fun _ => ⟨fun n hn => ?_, fun n hn => ?_⟩⟩
    · have := q.2.1; simp only at this; rw [this]; exact Proved.Transfer.answered_idle _ _ _ ht
    · have := q.1 _ _ hn
      rw [e, b2 _ (Ne.symm hne), a1] at this
      have := Proved.Ledger.record_holds _ _ _ _ _ hm₁ this
      rw [hl₁] at this
      have e : n - (0 - req.amount) = n + req.amount := by omega
      rwa [e] at this
    · have := q.1 _ _ hn
      rw [e, b1] at this
      have := Proved.Ledger.record_holds _ _ _ _ _ hm₂ this
      rwa [hl₂, a2 _ hne] at this
  · rename_i hok
    simp only [bind_ok, pure_ok] at h
    obtain ⟨t, ht, z, hz, h⟩ := h
    cases h
    have q := resume_ok (u := z.1) (st' := z.2.1) (ctx' := z.2.2) hz none
    refine ⟨q.2.2, ?_, fun _ a n hn => ?_, fun h => absurd h hok⟩
    · have := q.2.1; simp only at this; rw [this]; exact Proved.Transfer.answered_idle _ _ _ ht
    · have := q.1 _ _ hn
      cases a <;> exact this

/-! ## The trace: what the bank has said and what it has been asked -/

private theorem same_account (a b : Account) : (Account.toValue a).same (Account.toValue b) = decide (a = b) := by
  cases a <;> cases b <;> decide

private theorem is_kind (k : Kind) (s : String) : (Kind.toValue k).is "Kind" s =
    (match k with | .History => s == "History" | .Transfer => s == "Transfer" | .Watch => s == "Watch") := by
  cases k <;> simp [Kind.toValue, Value.is]

/-- A request as the trace has it. -/
private def ask (q : BankRequest) (id : Nat) : Request := ⟨"bank", BankRequest.toValue q, id⟩

private theorem ask_kind (q : BankRequest) (id : Nat) (s : String) : (ask q id).kind s = (Kind.toValue q.kind).is "Kind" s := rfl
private theorem ask_about (q : BankRequest) (id : Nat) (a : Account) :
    (ask q id).about a.toValue = decide (q.account = a) := same_account _ _
private theorem ask_to (q : BankRequest) (id : Nat) (a : Account) :
    ((ask q id).body.get "to").same a.toValue = decide (q.to = a) := same_account _ _
private theorem ask_amount (q : BankRequest) (id : Nat) : (ask q id).amount = q.amount := rfl

private theorem reported_told (r : BankReply) : reported (BankReply.toValue r) = told r := by
  have : ∀ ts : List Txn, ((ts.map fun v => Txn.toValue v).map (fun v => (v.get "amount").toInt)) = ts.map (·.amount) := by
    intro ts; induction ts with
    | nil => rfl
    | cons t ts ih => simp only [List.map_cons, ih]; rfl
  show r.opening + (((r.txns.map fun v => Txn.toValue v).map (fun v => (v.get "amount").toInt))).sum = _
  rw [this]; rfl

/-- `known` after one more step. -/
private def learn (a : Account) (k : Option Int) (q : BankRequest) (r : BankReply) : Option Int :=
  if q.kind = .History ∧ q.account = a then if r.ok then some (told r) else none
  else if q.kind = .Watch ∧ q.account = a ∧ r.ok then some (told r)
  else if q.kind = .Transfer ∧ r.ok then
    if q.account = a then k.map (· - q.amount)
    else if q.to = a then k.map (· + q.amount)
    else k
  else k

private theorem known_reply {tr : Trace} {a : Account} {s : Step} {q : BankRequest} {id : Nat} {r : BankReply}
    (h : s.did = .reply (ask q id) (BankReply.toValue r)) :
    known (tr ++ [s]) a.toValue = learn a (known tr a.toValue) q r := by
  have ok : ((BankReply.toValue r).get "ok").toBool = r.ok := rfl
  simp only [known, List.foldl_append, List.foldl_cons, List.foldl_nil, h, ask_kind, ask_about, ask_to,
    ask_amount, is_kind, ok, reported_told]
  simp only [learn, ask]
  cases q.kind <;> simp

private theorem known_other {tr : Trace} {a : Value} {s : Step} (h : ∀ q r, s.did ≠ .reply q r) :
    known (tr ++ [s]) a = known tr a := by
  simp only [known, List.foldl_append, List.foldl_cons, List.foldl_nil]

private abbrev W := Model.World State BankRequest

private def transfersIn (ps : List (Nat × BankRequest)) : List (Nat × BankRequest) :=
  ps.filter fun x => decide (x.2.kind = .Transfer)

/-- What is true after any run. -/
private structure Inv (tr : Trace) (w : W) : Prop where
  /-- A known balance is what the bank has told us. -/
  bal : ∀ a n, Holds (led w.st a) n → known tr a.toValue = some n
  /-- Unless a move is under way, no transfer is waiting for an answer. -/
  idle : ¬ Sending w.st.«move» → transfersIn w.pending = []
  /-- Never two at once. -/
  one : (transfersIn w.pending).length ≤ 1
  ne : ∀ x ∈ w.pending, x.2.kind = .Transfer → x.2.to ≠ x.2.account

private theorem news_numbered {qs : List BankRequest} (h : News qs) (n : Nat) :
    transfersIn (qs.zipIdx.map fun (q, i) => (n + i, q)) = [] := by
  simp only [transfersIn, List.filter_eq_nil_iff, List.mem_map]
  rintro _ ⟨⟨q, i⟩, hm, rfl⟩
  have := h q (List.fst_mem_of_mem_zipIdx hm)
  simpa using this

private theorem mem_numbered {qs : List BankRequest} {n : Nat} {x : Nat × BankRequest}
    (h : x ∈ qs.zipIdx.map fun (q, i) => (n + i, q)) : x.2 ∈ qs := by
  simp only [List.mem_map] at h
  obtain ⟨⟨q, i⟩, hm, rfl⟩ := h
  exact List.fst_mem_of_mem_zipIdx hm

/-- Sending only requests for news keeps what is true of the pending ones. -/
private theorem inv_news {tr : Trace} {w : W} {st : State} {qs : List BankRequest} (hn : News qs)
    (bal : ∀ a n, Holds (led st a) n → known tr a.toValue = some n)
    (idle : ¬ Sending st.«move» → transfersIn w.pending = [])
    (one : (transfersIn w.pending).length ≤ 1)
    (ne : ∀ x ∈ w.pending, x.2.kind = .Transfer → x.2.to ≠ x.2.account) :
    Inv tr (model.send w st qs).1 := by
  have e : transfersIn (model.send w st qs).1.pending = transfersIn w.pending := by
    simp only [Model.send, transfersIn, List.filter_append]
    have := news_numbered hn w.next
    simp only [transfersIn] at this
    rw [this, List.append_nil]
  refine ⟨bal, fun h => by rw [e]; exact idle h, by rw [e]; exact one, fun x hx hk => ?_⟩
  simp only [Model.send, List.mem_append] at hx
  rcases hx with hx | hx
  · exact ne x hx hk
  · exact absurd hk (hn _ (mem_numbered hx))

/-- What the promise says of one request. -/
private def Within (past : Trace) (q : Request) : Prop :=
  (!(q.server == "bank" && q.kind "Transfer") ||
    let a := q.body.get "account"
    let out := ((unanswered past).filter (·.about a)).map (·.amount) |>.sum
    0 < q.amount && !(q.body.get "to").same a
      && match known past a with
        | some k => q.amount ≤ k - out
        | none => false) = true

private theorem within_news {past : Trace} {w : W} {st : State} {qs : List BankRequest} (hn : News qs) :
    ∀ q ∈ (model.send w st qs).2, Within past q := by
  intro q hq
  simp only [Model.send, List.mem_map] at hq
  obtain ⟨x, hx, rfl⟩ := hq
  have h := hn _ (mem_numbered (List.mem_map.mpr hx))
  have : (ask x.2 x.1).kind "Transfer" = false := by
    rw [ask_kind, is_kind]; cases hk : x.2.kind <;> simp_all
  have e : Request.kind { server := model.server, body := model.req x.2, id := x.1 } "Transfer" = false := this
  simp [Within, e]

private theorem unanswered_nil {tr : Trace} {w : W} (hr : model.Run tr w)
    (h : transfersIn w.pending = []) : unanswered tr = [] := by
  simp only [unanswered, transfers, List.filter_eq_nil_iff, List.mem_filter]
  rintro q ⟨hq, hk⟩ hn
  obtain ⟨id, q', hm, rfl⟩ := Model.Run.pending model hr q hq (by simpa using hn)
  have hk : (ask q' id).kind "Transfer" = true := hk
  rw [ask_kind, is_kind] at hk
  have : (id, q') ∈ transfersIn w.pending := by
    simp only [transfersIn, List.mem_filter]
    refine ⟨hm, ?_⟩
    cases hk' : q'.kind <;> simp_all
  rw [h] at this; cases this

private theorem erase_transfer {ps : List (Nat × BankRequest)} {k : Nat} {x : Nat × BankRequest}
    (h : ps[k]? = some x) (hk : x.2.kind = .Transfer) (one : (transfersIn ps).length ≤ 1) :
    transfersIn (ps.eraseIdx k) = [] := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp h
  have e : ps = ps.take k ++ ps[k] :: ps.drop (k + 1) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  rw [List.eraseIdx_eq_take_drop_succ]
  rw [e] at one
  simp only [transfersIn, List.filter_append, List.filter_cons, hk, decide_true, if_true,
    List.length_append, List.length_cons] at one ⊢
  rw [List.append_eq_nil_iff]
  exact ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩

private theorem erase_sub {ps : List (Nat × BankRequest)} (k : Nat) :
    (transfersIn (ps.eraseIdx k)).Sublist (transfersIn ps) :=
  (List.eraseIdx_sublist ps k).filter _

private theorem init_ok {st : State} {ctx : Ctx} (h : «init» ⟨[]⟩ = .ok (st, ctx)) :
    News ctx.«bank» ∧ ¬ Sending st.«move» ∧ ∀ a n, ¬ Holds (led st a) n := by
  simp only [«init», bind_ok, pure_ok] at h
  obtain ⟨q₁, h₁, q₂, h₂, c, hc, s, hs, t, ht, h⟩ := h
  cases h
  refine ⟨news_snoc (news_snoc (by intro q hq; cases hq) (history_of_ok h₁)) (history_of_ok h₂),
    Proved.Transfer.no_transfer_idle _ ht, fun a n hn => ?_⟩
  have := hn.1
  cases a
  · rw [show led _ Account.Checking = c from rfl, Proved.Ledger.no_ledger_status _ _ hc] at this; cases this
  · rw [show led _ Account.Savings = s from rfl, Proved.Ledger.no_ledger_status _ _ hs] at this; cases this

private theorem now_snoc (tr : Trace) (s : Step) : Trace.now (tr ++ [s]) = s := by simp [Trace.now]
private theorem before_snoc (tr : Trace) (s : Step) : Trace.before (tr ++ [s]) = tr := by simp [Trace.before]

/-- A tap that the app acts on. -/
private theorem inv_update {tr : Trace} {w : W} {st : State} {ctx : Ctx} {m : Msg} {s : Step}
    (hr : model.Run tr w) (inv : Inv tr w) (hu : «update» w.st m ⟨[]⟩ = .ok (st, ctx))
    (hs : ∀ q r, s.did ≠ .reply q r) :
    Inv (tr ++ [s]) (model.send w st ctx.«bank»).1 ∧ ∀ q ∈ (model.send w st ctx.«bank»).2, Within tr q := by
  obtain ⟨same, h⟩ := update_ok hu
  have bal : ∀ a n, Holds (led st a) n → known (tr ++ [s]) a.toValue = some n := by
    intro a n hn; rw [known_other hs]; exact inv.bal a n (same a n hn)
  rcases h with ⟨hn, hm⟩ | ⟨q, n, hq, hk, hne, hidle, hsend, hpos, hle, hh⟩
  · exact ⟨inv_news hn bal (fun h => inv.idle (mt hm.mpr h)) inv.one inv.ne, within_news hn⟩
  · have empty := inv.idle hidle
    rw [hq]
    have e : (model.send w st [q]).1.pending = w.pending ++ [(w.next, q)] := rfl
    have e2 : (model.send w st [q]).2 = [ask q w.next] := rfl
    refine ⟨⟨bal, fun h => absurd hsend h, ?_, ?_⟩, ?_⟩
    · rw [e]
      simp only [transfersIn, List.filter_append] at empty ⊢
      rw [empty]; simp [hk]
    · rw [e]; intro x hx hxk
      rcases List.mem_append.mp hx with hx | hx
      · exact inv.ne x hx hxk
      · simp at hx; subst hx; exact hne
    · rw [e2]
      intro x hx; simp at hx; subst hx
      have ha : (ask q w.next).body.get "account" = q.account.toValue := rfl
      have ht := ask_to q w.next q.account
      simp only [Within, unanswered_nil hr empty, ha, ht, inv.bal _ _ hh, ask_amount]
      simp [hpos, hne, hle]

/-- A reply from the bank. -/
private theorem inv_reply {tr : Trace} {w : W} {st : State} {ctx : Ctx} {k id : Nat} {q : BankRequest}
    {r : BankReply} {s : Step} (inv : Inv tr w) (hk : w.pending[k]? = some (id, q))
    (hu : «on_bank» w.st q r ⟨[]⟩ = .ok (st, ctx)) (hs : s.did = .reply (ask q id) (BankReply.toValue r)) :
    Inv (tr ++ [s]) (model.send { w with pending := w.pending.eraseIdx k } st ctx.«bank»).1 ∧
      ∀ x ∈ (model.send { w with pending := w.pending.eraseIdx k } st ctx.«bank»).2, Within tr x := by
  have ne : ∀ x ∈ w.pending.eraseIdx k, x.2.kind = .Transfer → x.2.to ≠ x.2.account :=
    fun x hx => inv.ne x (List.mem_of_mem_eraseIdx hx)
  have one := Nat.le_trans (erase_sub k).length_le inv.one
  by_cases ht : q.kind = .Transfer
  · have hne := inv.ne _ (List.mem_of_getElem? hk) ht
    obtain ⟨hn, hidle, hno, hyes⟩ := transfer_ok ht hne hu
    refine ⟨inv_news hn ?_ (fun _ => erase_transfer hk ht inv.one) one ne, within_news hn⟩
    intro a n hh
    rw [known_reply hs]
    cases ho : r.ok with
    | false => simp [learn, ht, ho, inv.bal a n (hno ho a n hh)]
    | true =>
      obtain ⟨h1, h2⟩ := hyes ho
      by_cases ha : q.account = a
      · subst ha
        simp [learn, ht, ho, inv.bal _ _ (h1 n hh)]
      · have hto : q.to = a := by
          revert ha hne; cases q.account <;> cases q.to <;> cases a <;> simp
        subst hto
        simp [learn, ht, ho, ha, inv.bal _ _ (h2 n hh)]
  · obtain ⟨hn, hm, hother, hthis⟩ := news_ok ht hu
    refine ⟨inv_news hn ?_ (fun h => ?_) one ne, within_news hn⟩
    · intro a n hh
      rw [known_reply hs]
      by_cases ha : q.account = a
      · subst ha
        rcases hthis n hh with ⟨ho, rfl⟩ | ⟨ho, hw, hold⟩
        · revert ht; cases hq : q.kind <;> simp [learn, ho, hq]
        · simp [learn, ho, hw, inv.bal _ _ hold]
      · rw [hother a (Ne.symm ha)] at hh
        simp [learn, ha, ht, inv.bal a n hh]
    · rw [hm] at h
      have := (erase_sub (ps := w.pending) k)
      rw [inv.idle h] at this
      exact List.sublist_nil.mp this

private theorem inv_run {tr : Trace} {w : W} (hr : model.Run tr w) :
    Inv tr w ∧ ∀ q ∈ tr.now.sent, Within tr.before q := by
  induction hr with
  | start hs =>
    simp only [Model.start, model, bind_ok, pure_ok] at hs
    obtain ⟨_, ⟨⟨st, ctx⟩, hi, rfl⟩, items, _, hs⟩ := hs
    cases hs
    obtain ⟨hn, hidle, hno⟩ := init_ok hi
    exact ⟨inv_news (w := ⟨st, [], 0⟩) hn (fun a n h => absurd h (hno a n)) (fun _ => rfl) (by simp [transfersIn])
      (by intro x hx; cases hx), within_news (w := ⟨st, [], 0⟩) (st := st) hn⟩
  | @tap tr w w' s pos hr ht ih =>
    obtain ⟨inv, _⟩ := ih
    rw [now_snoc, before_snoc]
    simp only [Model.tap, bind_ok] at ht
    obtain ⟨items, _, ht⟩ := ht
    split at ht
    · simp only [pure_ok] at ht; cases ht
      refine ⟨⟨fun a n h => ?_, inv.idle, inv.one, inv.ne⟩, by intro q hq; cases hq⟩
      rw [known_other (by intro q r h; cases h)]; exact inv.bal a n h
    · simp only [model, bind_ok, pure_ok] at ht
      obtain ⟨_, ⟨⟨st, ctx⟩, hu, rfl⟩, _, _, ht⟩ := ht
      cases ht
      exact inv_update hr inv hu (by intro q r h; cases h)
  | @answer tr w w' s k r hr _ ha ih =>
    obtain ⟨inv, _⟩ := ih
    rw [now_snoc, before_snoc]
    simp only [Model.answer] at ha
    split at ha
    · rename_i id q hk
      simp only [model, bind_ok, pure_ok] at ha
      obtain ⟨_, ⟨⟨st, ctx⟩, hu, rfl⟩, _, _, ha⟩ := ha
      cases ha
      exact inv_reply inv hk hu rfl
    · cases ha

theorem promise_move_within_balance : Bank.model.Keeps moveWithinBalance := by
  intro tr w h
  simp only [moveWithinBalance, List.all_eq_true]
  exact (inv_run h).2

end Bank.Proof.App
