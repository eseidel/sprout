module
public import apps.bank.proofs.App
import apps.bank.proved.Ledger
import apps.bank.proved.Transfer
import Sprout.Lemmas

/-! # Bank: the transactions the app holds are the ones the bank has sent

After any run, the app's day is the latest the bank has given, a known account lists what
the bank last sent and the moves confirmed since, and an account there is no doubt about is
known. Nothing here can see inside the modules: only their specs. -/

@[expose] public section
namespace Bank.Proof.History
open Sprout Sprout.Clean Sprout.Lemmas Promises.Bank Bank.Spec.Ledger Bank.Spec.Transfer Bank.Proof.App

/-! ## One more step of a trace -/

def isReply (s : Step) : Prop := ∃ q r, s.did = .reply q r

/-- What `knownChanges` does with each step. -/
def changesStep (a : Value) (st : Int × Option (Int × List (Int × Int))) (s : Step) :
    Int × Option (Int × List (Int × Int)) :=
  let (today, k) := st
  match s.did with
  | .reply q r =>
    let ok := (r.get "ok").toBool
    if q.server != "bank" then st
    else if q.kind "Transfer" then
      if !ok then st
      else if q.about a then (today, k.map fun (o, ts) => (o, ts ++ [(today, -q.amount)]))
      else if (q.body.get "to").same a then
        (today, k.map fun (o, ts) => (o, ts ++ [(today, q.amount)]))
      else st
    else
      let today := if ok then max today (r.get "today").toInt else today
      if !q.about a then (today, k)
      else if ok then
        (today, some ((r.get "opening").toInt,
          (r.get "txns").toList.map fun t => ((t.get "day").toInt, (t.get "amount").toInt)))
      else if q.kind "History" then (today, none)
      else (today, k)
  | _ => st

theorem knownChanges_eq (tr : Trace) (a : Value) :
    knownChanges tr a = (tr.foldl (changesStep a) (0, none)).2 := rfl

theorem latestDay_reply {tr : Trace} {s : Step} {q : BankRequest} {id : Nat} {r : BankReply}
    (h : s.did = .reply (ask q id) (BankReply.toValue r)) :
    latestDay (tr ++ [s]) = if q.kind ≠ .Transfer ∧ r.ok = true then max (latestDay tr) r.today else latestDay tr := by
  have ok : ((BankReply.toValue r).get "ok").toBool = r.ok := rfl
  have day : ((BankReply.toValue r).get "today").toInt = r.today := rfl
  have e : Trace.repliesFrom [s] "bank" = [(ask q id, BankReply.toValue r)] := by
    simp [Trace.repliesFrom, h, ask]
  have e' : Trace.repliesFrom (tr ++ [s]) "bank" = tr.repliesFrom "bank" ++ [(ask q id, BankReply.toValue r)] := by
    rw [← e]; simp [Trace.repliesFrom]
  simp only [latestDay, e', List.foldl_append, List.foldl_cons, List.foldl_nil, ask_kind, is_kind, ok, day]
  cases q.kind <;> simp

theorem latestDay_other {tr : Trace} {s : Step} (h : ¬ isReply s) : latestDay (tr ++ [s]) = latestDay tr := by
  have : Trace.repliesFrom (tr ++ [s]) "bank" = tr.repliesFrom "bank" := by
    simp only [Trace.repliesFrom, List.filterMap_append]
    cases hd : s.did <;> simp [hd]
    exact absurd ⟨_, _, hd⟩ h
  simp only [latestDay, this]

theorem changesStep_other {a : Value} {s : Step} (h : ¬ isReply s) (st) : changesStep a st s = st := by
  simp only [changesStep]
  split
  · rename_i hd; exact absurd ⟨_, _, hd⟩ h
  · rfl

theorem knownChanges_other {tr : Trace} {a : Value} {s : Step} (h : ¬ isReply s) :
    knownChanges (tr ++ [s]) a = knownChanges tr a := by
  simp only [knownChanges_eq, List.foldl_append, List.foldl_cons, List.foldl_nil, changesStep_other h]

/-- `knownChanges` after a reply, given the day so far. -/
def learnChanges (a : Account) (day : Int) (k : Option (Int × List (Int × Int))) (q : BankRequest) (r : BankReply) :
    Option (Int × List (Int × Int)) :=
  if q.kind = .Transfer then
    if r.ok = false then k
    else if q.account = a then k.map fun (o, ts) => (o, ts ++ [(day, -q.amount)])
    else if q.to = a then k.map fun (o, ts) => (o, ts ++ [(day, q.amount)])
    else k
  else if q.account ≠ a then k
  else if r.ok = true then some (r.opening, r.txns.map fun t => (t.day, t.amount))
  else if q.kind = .History then none
  else k

theorem changesStep_reply {a : Account} {s : Step} {q : BankRequest} {id : Nat} {r : BankReply}
    (h : s.did = .reply (ask q id) (BankReply.toValue r)) (d : Int) (k) :
    changesStep a.toValue (d, k) s =
      (if q.kind ≠ .Transfer ∧ r.ok = true then max d r.today else d, learnChanges a d k q r) := by
  have ok : ((BankReply.toValue r).get "ok").toBool = r.ok := rfl
  have day : ((BankReply.toValue r).get "today").toInt = r.today := rfl
  have op : ((BankReply.toValue r).get "opening").toInt = r.opening := rfl
  have tx : ((BankReply.toValue r).get "txns").toList.map (fun t => ((t.get "day").toInt, (t.get "amount").toInt))
      = r.txns.map fun t => (t.day, t.amount) := by
    show (r.txns.map fun v => Txn.toValue v).map _ = _
    rw [List.map_map]; rfl
  have srv : (ask q id).server = "bank" := rfl
  simp only [changesStep, h, ask_kind, ask_about, ask_to, ask_amount, is_kind, ok, day, op, tx, srv, learnChanges]
  cases hk : q.kind <;> cases ho : r.ok <;> by_cases ha : q.account = a <;> by_cases ht : q.to = a <;> simp [ha, ht]

theorem snoc_induction {α : Type} {P : List α → Prop} (nil : P []) (snoc : ∀ l x, P l → P (l ++ [x])) :
    ∀ l, P l := by
  have : ∀ l : List α, P l.reverse := by
    intro l; induction l with
    | nil => exact nil
    | cons x l ih => rw [List.reverse_cons]; exact snoc _ _ ih
  intro l; have := this l.reverse; rwa [List.reverse_reverse] at this

theorem changes_fst (a : Account) {tr : Trace} (h : ∀ s ∈ tr, ∀ q r, s.did = .reply q r →
      ∃ q' id r', q = ask q' id ∧ r = BankReply.toValue r') :
    (tr.foldl (changesStep a.toValue) (0, none)).1 = latestDay tr := by
  induction tr using snoc_induction with
  | nil => rfl
  | snoc tr s ih =>
    have ih := ih fun s hs => h s (List.mem_append_left _ hs)
    by_cases hr : isReply s
    · obtain ⟨q, r, hd⟩ := hr
      obtain ⟨q', id, r', rfl, rfl⟩ := h s (List.mem_append_right _ List.mem_cons_self) _ _ hd
      rw [latestDay_reply hd, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
      exact congrArg Prod.fst (changesStep_reply hd _ _)
    · rw [latestDay_other hr, List.foldl_append, List.foldl_cons, List.foldl_nil, changesStep_other hr, ih]

/-- Every reply in the trace is one the bank could send, to a request of the app's. -/
def Typed (tr : Trace) : Prop := ∀ s ∈ tr, ∀ q r, s.did = .reply q r →
  ∃ q' id r', q = ask q' id ∧ r = BankReply.toValue r'

theorem knownChanges_reply {tr : Trace} {a : Account} {s : Step} {q : BankRequest} {id : Nat} {r : BankReply}
    (ht : Typed tr) (h : s.did = .reply (ask q id) (BankReply.toValue r)) :
    knownChanges (tr ++ [s]) a.toValue = learnChanges a (latestDay tr) (knownChanges tr a.toValue) q r := by
  rw [knownChanges_eq, List.foldl_append, List.foldl_cons, List.foldl_nil, knownChanges_eq, ← changes_fst a ht]
  exact congrArg Prod.snd (changesStep_reply h _ _)

theorem latestHistory_other {tr : Trace} {a : Value} {s : Step} (h : ¬ isReply s) :
    latestHistory (tr ++ [s]) a = latestHistory tr a := by
  simp only [latestHistory, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append]
  rw [List.dropWhile_cons_of_pos]
  cases hd : s.did <;> simp
  exact absurd ⟨_, _, hd⟩ h

theorem latestHistory_reply {tr : Trace} {a : Account} {s : Step} {q : BankRequest} {id : Nat} {r : BankReply}
    (h : s.did = .reply (ask q id) (BankReply.toValue r)) :
    latestHistory (tr ++ [s]) a.toValue =
      if q.account = a ∧ (q.kind = .History ∨ (q.kind = .Watch ∧ r.ok = true))
      then some (BankReply.toValue r, !(unanswered tr).isEmpty) else latestHistory tr a.toValue := by
  have ok : ((BankReply.toValue r).get "ok").toBool = r.ok := rfl
  have srv : (ask q id).server = "bank" := rfl
  simp only [latestHistory, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append]
  by_cases c : q.account = a ∧ (q.kind = .History ∨ (q.kind = .Watch ∧ r.ok = true))
  · rw [if_pos c, List.dropWhile_cons_of_neg]
    · simp only [h, List.reverse_reverse]
    · simp only [h, srv, ask_about, ask_kind, is_kind, ok]
      rcases c with ⟨c1, c2 | ⟨c2, c3⟩⟩
      · simp [c1, c2]
      · simp [c1, c2, c3]
  · rw [if_neg c, List.dropWhile_cons_of_pos]
    simp only [h, srv, ask_about, ask_kind, is_kind, ok]
    cases hk : q.kind <;> cases ho : r.ok <;> simp_all

/-! ## Requests still waiting -/

theorem replyTo_snoc (tr : Trace) (s : Step) (q : Request) (h : tr.replyTo q = none)
    (hs : ∀ q' r, s.did = .reply q' r → q'.id ≠ q.id) : Trace.replyTo (tr ++ [s]) q = none := by
  simp only [Trace.replyTo, List.findSome?_append, Option.or_eq_none_iff] at h ⊢
  refine ⟨h, ?_⟩
  simp only [List.findSome?_cons, List.findSome?_nil]
  cases hd : s.did <;> simp
  simp [hs _ _ hd]

theorem sentTo_mono {tr : Trace} {s : Step} {q : Request} (h : q ∈ tr.sentTo "bank") :
    q ∈ Trace.sentTo (tr ++ [s]) "bank" := by
  simp only [Trace.sentTo, List.flatMap_append, List.mem_append] at h ⊢
  exact Or.inl h

/-- A request in `tr` that `s` doesn't answer is still waiting after it. -/
theorem unanswered_mono {tr : Trace} {s : Step} {q : Request} (h : q ∈ unanswered tr)
    (hs : ∀ q' r, s.did = .reply q' r → q'.id ≠ q.id) : q ∈ unanswered (tr ++ [s]) := by
  simp only [unanswered, transfers, List.mem_filter, Option.isNone_iff_eq_none] at h ⊢
  exact ⟨⟨sentTo_mono h.1.1, h.1.2⟩, replyTo_snoc _ _ _ h.2 hs⟩

theorem beingAsked_mono {tr : Trace} {s : Step} {a : Account} (h : beingAsked tr a.toValue = true)
    (hs : ∀ q ∈ tr.sentTo "bank", tr.replyTo q = none → q.kind "History" = true → q.about a.toValue = true →
      ∀ q' r, s.did = .reply q' r → q'.id ≠ q.id) : beingAsked (tr ++ [s]) a.toValue = true := by
  simp only [beingAsked, List.any_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at h ⊢
  obtain ⟨q, hq, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨q, sentTo_mono hq, ⟨h1, h2⟩, replyTo_snoc _ _ _ h3 (hs q hq h3 h1 h2)⟩

/-- If there is no doubt about `a` after `s`, and `s` brought no history of it and answered
no request for one, there was none before. -/
theorem certain_before {tr : Trace} {s : Step} {a : Account} (h : isCertain (tr ++ [s]) a.toValue = true)
    (hl : latestHistory (tr ++ [s]) a.toValue = latestHistory tr a.toValue)
    (hs : ∀ q ∈ tr.sentTo "bank", tr.replyTo q = none → q.kind "History" = true → q.about a.toValue = true →
      ∀ q' r, s.did = .reply q' r → q'.id ≠ q.id) : isCertain tr a.toValue = true := by
  simp only [isCertain, hl, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  refine ⟨?_, h.2⟩
  cases hb : beingAsked tr a.toValue with
  | false => rfl
  | true => rw [beingAsked_mono hb hs] at h; exact absurd h.1 (by simp)

theorem isSound_sound {r : BankReply} (h : isSound (BankReply.toValue r) = true) : Sound r := by
  have ok : ((BankReply.toValue r).get "ok").toBool = r.ok := rfl
  have day : ((BankReply.toValue r).get "today").toInt = r.today := rfl
  have op : ((BankReply.toValue r).get "opening").toInt = r.opening := rfl
  have tx : ((BankReply.toValue r).get "txns").toList = r.txns.map fun v => Txn.toValue v := rfl
  simp only [isSound, cannotBeRight, reported_told, ok, day, op, tx, List.map_map, List.map_cons, List.sum_cons,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff,
    decide_eq_false_iff_not, List.any_eq_false] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rcases h2 with h2 | ⟨h2, h5⟩
  · rw [h1] at h2; cases h2
  refine ⟨h1, by omega, h3, fun t ht => ?_, h4⟩
  have := h5 _ (List.mem_map_of_mem (f := fun v => Txn.toValue v) ht)
  have d : ((Txn.toValue t).get "day").toInt = t.day := rfl
  simp only [d, Bool.or_eq_true, decide_eq_true_eq, not_or] at this
  omega

/-! ## What is true after any run -/

/-- If `l` is known, it lists the changes `k` (with no regard to order), none of them from
after `day`, and none of them enormous. -/
def Lists (day : Int) (k : Option (Int × List (Int × Int))) (l : Ledger) : Prop :=
  Ready l → ∀ es, «entries» l = .ok es → ∃ o ts, k = some (o, ts) ∧ (es.map row).Perm ts ∧
    ∀ e ∈ es, e.day ≤ day ∧ -3000000000 ≤ e.amount ∧ e.amount ≤ 3000000000

theorem Lists.still {d : Int} {k} {l l' : Ledger} (h : Lists d k l) (s : Still l l') : Lists d k l' := by
  intro hr es he
  have hr' := s.1.mp hr
  exact h hr' es (by rw [← s.2 hr']; exact he)

theorem Lists.later {d d' : Int} {k} {l : Ledger} (h : Lists d k l) (hd : d ≤ d') : Lists d' k l := by
  intro hr es he
  obtain ⟨o, ts, h1, h2, h3⟩ := h hr es he
  exact ⟨o, ts, h1, h2, fun e hm => by have := h3 e hm; omega⟩

theorem Lists.record {d n : Int} {k} {l l' : Ledger} (h : Lists d k l) (hr : «record» l d n = .ok l')
    (h1 : -3000000000 ≤ n) (h2 : n ≤ 3000000000) : Lists d (k.map fun (o, ts) => (o, ts ++ [(d, n)])) l' := by
  intro hl es he
  obtain ⟨hs, es₀, e, h0, he', hrow⟩ := Proved.Ledger.record_adds _ _ _ _ hr
  rw [he'] at he; cases he
  obtain ⟨o, ts, hk, hp, hb⟩ := h (by rw [Ready, ← hs]; exact hl) es₀ h0
  refine ⟨o, ts ++ [(d, n)], by simp [hk], ?_, fun x hx => ?_⟩
  · rw [List.map_append, List.map_singleton, hrow]; exact hp.append_right _
  · rcases List.mem_append.mp hx with hx | hx
    · exact hb x hx
    · simp only [List.mem_singleton] at hx; subst hx
      simp only [row, Prod.mk.injEq] at hrow
      omega

structure Hist (tr : Trace) (w : W) : Prop where
  typed : Typed tr
  day : w.st.«today» = latestDay tr
  lists : ∀ a : Account, Lists w.st.«today» (knownChanges tr a.toValue) (led w.st a)
  certain : ∀ a : Account, isCertain tr a.toValue = true → Ready (led w.st a)
  /-- Nothing but a tap leaves the home page. -/
  home : (∀ s ∈ tr, ∀ p l, s.did ≠ .tap p l) → w.st.«page» = .Home
  /-- No two requests waiting have the same number. -/
  ids : ∀ x ∈ w.pending, ∀ y ∈ w.pending, x.1 = y.1 → x = y
  next : ∀ x ∈ w.pending, x.1 < w.next
  past : ∀ s ∈ tr, ∀ q r, s.did = .reply q r → q.id < w.next
  moving : Sending w.st.«move» → ∃ q, q ∈ unanswered tr

theorem mem_numbered' {qs : List BankRequest} {n : Nat} {x : Nat × BankRequest}
    (h : x ∈ qs.zipIdx.map fun (q, i) => (n + i, q)) : n ≤ x.1 ∧ x.1 < n + qs.length ∧ qs[x.1 - n]? = some x.2 := by
  simp only [List.mem_map] at h
  obtain ⟨⟨q, i⟩, hm, rfl⟩ := h
  have := List.mem_zipIdx_iff_getElem?.mp hm
  simp only at this ⊢
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp this
  refine ⟨by omega, by omega, ?_⟩
  rw [show n + i - n = i by omega]; exact this

/-- Sending requests keeps their numbers apart. -/
theorem send_ids {w : W} (st : State) (qs : List BankRequest)
    (ids : ∀ x ∈ w.pending, ∀ y ∈ w.pending, x.1 = y.1 → x = y) (next : ∀ x ∈ w.pending, x.1 < w.next) :
    (∀ x ∈ (model.send w st qs).1.pending, ∀ y ∈ (model.send w st qs).1.pending, x.1 = y.1 → x = y) ∧
    (∀ x ∈ (model.send w st qs).1.pending, x.1 < (model.send w st qs).1.next) ∧
    w.next ≤ (model.send w st qs).1.next := by
  simp only [Model.send, List.mem_append]
  refine ⟨?_, ?_, by omega⟩
  · rintro x (hx | hx) y (hy | hy) e
    · exact ids x hx y hy e
    · have := next x hx; have := mem_numbered' hy; omega
    · have := next y hy; have := mem_numbered' hx; omega
    · have a := mem_numbered' hx; have b := mem_numbered' hy
      rw [e, b.2.2] at a
      obtain ⟨_, _, a⟩ := a
      cases x; cases y; simp_all
  · rintro x (hx | hx)
    · have := next x hx; omega
    · exact (mem_numbered' hx).2.1

theorem certain_other {tr : Trace} {s : Step} {a : Account} (hs : ¬ isReply s)
    (h : isCertain (tr ++ [s]) a.toValue = true) : isCertain tr a.toValue = true :=
  certain_before h (latestHistory_other hs) fun _ _ _ _ _ _ _ hd => absurd ⟨_, _, hd⟩ hs

theorem typed_other {tr : Trace} {s : Step} (h : Typed tr) (hs : ¬ isReply s) : Typed (tr ++ [s]) := by
  intro x hx q r hd
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx q r hd
  · simp only [List.mem_singleton] at hx; subst hx; exact absurd ⟨_, _, hd⟩ hs

theorem past_other {tr : Trace} {s : Step} {n m : Nat} (h : ∀ s ∈ tr, ∀ q r, s.did = .reply q r → q.id < n)
    (hm : n ≤ m) (hs : ¬ isReply s) : ∀ x ∈ tr ++ [s], ∀ q r, x.did = .reply q r → q.id < m := by
  intro x hx q r hd
  rcases List.mem_append.mp hx with hx | hx
  · exact Nat.lt_of_lt_of_le (h x hx q r hd) hm
  · simp only [List.mem_singleton] at hx; subst hx; exact absurd ⟨_, _, hd⟩ hs

/-- A tap that the app acts on. -/
theorem hist_update {tr : Trace} {w : W} {st : State} {ctx : Ctx} {m : Msg} {s : Step} {p : Pos} {l : String}
    (h : Hist tr w) (hu : «update» w.st m ⟨[]⟩ = .ok (st, ctx)) (hd : s.did = .tap p l)
    (hsent : s.sent = (model.send w st ctx.«bank»).2) :
    Hist (tr ++ [s]) (model.send w st ctx.«bank»).1 := by
  have hs : ¬ isReply s := by rintro ⟨q, r, e⟩; rw [hd] at e; cases e
  obtain ⟨_, hm, ht, hstill⟩ := update_ok hu
  obtain ⟨i1, i2, i3⟩ := send_ids (w := w) st ctx.«bank» h.ids h.next
  refine ⟨typed_other h.typed hs, ?_, fun a => ?_, fun a hc => ?_, fun hh => ?_, i1, i2, past_other h.past i3 hs, ?_⟩
  · rw [latestDay_other hs, ← h.day]; exact ht
  · rw [knownChanges_other hs]
    show Lists st.«today» _ (led st a)
    rw [ht]; exact (h.lists a).still (hstill a)
  · exact (hstill a).1.mpr (h.certain a (certain_other hs hc))
  · exact absurd hd (hh s (List.mem_append_right _ List.mem_cons_self) p l)
  · intro hsend
    have hsend : Sending st.«move» := hsend
    rcases hm with ⟨_, hiff⟩ | ⟨q, n, hq, hk, _⟩
    · obtain ⟨q, hq⟩ := h.moving (hiff.mp hsend)
      exact ⟨q, unanswered_mono hq fun _ _ e => absurd ⟨_, _, e⟩ hs⟩
    · have e : s.sent = [ask q w.next] := by rw [hsent, hq]; rfl
      refine ⟨ask q w.next, ?_⟩
      simp only [unanswered, transfers, List.mem_filter, Option.isNone_iff_eq_none]
      refine ⟨⟨?_, by rw [ask_kind, is_kind, hk]; rfl⟩, ?_⟩
      · simp only [Trace.sentTo, List.flatMap_append, List.mem_append]
        right; simp [e, ask]
      · simp only [Trace.replyTo, List.findSome?_eq_none_iff]
        intro x hx
        split
        · rename_i q' r hd'
          have := past_other h.past (Nat.le_refl _) hs x hx q' r hd'
          have : q'.id ≠ (ask q w.next).id := by simp only [ask]; omega
          simp [this]
        · rfl

/-- What is waiting for an answer is numbered apart from a pending request it isn't. -/
theorem id_ne {tr : Trace} {w : W} (hr : model.Run tr w) (h : Hist tr w) {id : Nat} {q : BankRequest}
    (hp : (id, q) ∈ w.pending) {q' : Request} (hq : q' ∈ tr.sentTo "bank") (ha : tr.replyTo q' = none)
    (hne : q' ≠ ask q id) : id ≠ q'.id := by
  obtain ⟨id', q'', hm, rfl⟩ := Model.Run.pending model hr q' hq ha
  intro e
  have := h.ids _ hp _ hm e
  cases this
  exact hne rfl

theorem moving_ok {st : State} {b : Bool} (h : «moving» st = .ok b) : b = true → Sending st.«move» := by
  simp only [«moving», bind_ok, pure_ok] at h
  obtain ⟨s, hs, rfl⟩ := h
  intro e
  simp only [decide_eq_true_eq] at e
  subst e; exact hs

theorem last_cases {tr : Trace} {s x : Step} {q : Request} {r : Value} (hx : x ∈ tr ++ [s])
    (hd : x.did = .reply q r) : (x ∈ tr) ∨ s.did = .reply q r := by
  rcases List.mem_append.mp hx with hx | hx
  · exact Or.inl hx
  · simp only [List.mem_singleton] at hx; subst hx; exact Or.inr hd

/-- A reply about news. -/
theorem news_facts {tr : Trace} {w : W} {st : State} {ctx : Ctx} {id : Nat} {q : BankRequest} {r : BankReply}
    {s : Step} (hr : model.Run tr w) (h : Hist tr w) (hp : (id, q) ∈ w.pending)
    (hu : «on_bank» w.st q r ⟨[]⟩ = .ok (st, ctx)) (hs : s.did = .reply (ask q id) (BankReply.toValue r))
    (hk : q.kind ≠ .Transfer) :
    st.«today» = latestDay (tr ++ [s]) ∧ st.«page» = w.st.«page» ∧
    (∀ a : Account, Lists st.«today» (knownChanges (tr ++ [s]) a.toValue) (led st a)) ∧
    (∀ a : Account, isCertain (tr ++ [s]) a.toValue = true → Ready (led st a)) ∧
    (Sending st.«move» → ∃ q, q ∈ unanswered (tr ++ [s])) := by
  obtain ⟨_, hmove, hpage, _, htoday, hother, mv, hmv, hrec⟩ := news_step hk hu
  have hle : w.st.«today» ≤ st.«today» := by rw [htoday]; split <;> omega
  refine ⟨?_, hpage, fun a => ?_, fun a hc => ?_, fun hsend => ?_⟩
  · rw [latestDay_reply hs, htoday, h.day]; simp [hk]
  · rw [knownChanges_reply h.typed hs]
    by_cases ha : q.account = a
    · subst ha
      intro hl es he
      rcases Proved.Ledger.received_entries _ _ _ _ _ _ hrec hl he with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
      · refine ⟨r.opening, _, by simp [learnChanges, hk, h1], h2, fun e hm => ?_⟩
        have := h3 e hm
        rw [htoday, if_pos h1]; omega
      · obtain ⟨o, ts, k1, k2, k3⟩ := h.lists q.account h3 es h4
        refine ⟨o, ts, by simp [learnChanges, h1, h2, k1], k2, fun e hm => ?_⟩
        have := k3 e hm; omega
    · rw [hother a (Ne.symm ha)]
      simp only [learnChanges, if_neg hk, ne_eq, ha, not_false_eq_true, if_true]
      exact (h.lists a).later hle
  · have hl := latestHistory_reply (tr := tr) (a := a) hs
    have before : ¬ (q.kind = .History ∧ q.account = a) →
        latestHistory (tr ++ [s]) a.toValue = latestHistory tr a.toValue → Ready (led w.st a) := by
      intro hn hl
      refine h.certain a (certain_before hc hl ?_)
      intro q' hq' ha' hk' hab' q'' r'' hd
      rw [hs] at hd; cases hd
      refine id_ne hr h hp hq' ha' ?_
      rintro rfl
      rw [ask_kind, is_kind] at hk'
      rw [ask_about, decide_eq_true_eq] at hab'
      apply hn; cases hq : q.kind <;> simp_all
    by_cases ha : q.account = a
    · subst ha
      by_cases hnew : q.kind = .History ∨ (q.kind = .Watch ∧ r.ok = true)
      · rw [if_pos ⟨rfl, hnew⟩] at hl
        simp only [isCertain, hl, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_false'] at hc
        obtain ⟨_, hsound, hidle⟩ := hc
        have : mv = false := by
          cases hmv' : mv with
          | false => rfl
          | true =>
            obtain ⟨x, hx⟩ := h.moving (moving_ok hmv hmv')
            rw [List.isEmpty_iff.mp hidle] at hx; cases hx
        subst this
        exact Proved.Ledger.received_sound _ _ _ _ hrec (isSound_sound hsound)
      · rw [if_neg (fun c => hnew c.2)] at hl
        have hw : q.kind = .Watch ∧ r.ok = false := by cases hq : q.kind <;> simp_all
        have := before (by simp [hw.1]) hl
        rw [hw.1] at hrec
        exact Proved.Ledger.received_failed_watch _ _ _ _ hrec hw.2 this
    · rw [if_neg (fun c => ha c.1)] at hl
      rw [hother a (Ne.symm ha)]
      exact before (fun c => ha c.2) hl
  · rw [hmove] at hsend
    obtain ⟨x, hx⟩ := h.moving hsend
    refine ⟨x, unanswered_mono hx fun q'' r'' hd => ?_⟩
    rw [hs] at hd; cases hd
    simp only [unanswered, transfers, List.mem_filter, Option.isNone_iff_eq_none] at hx
    refine id_ne hr h hp hx.1.1 hx.2 ?_
    rintro rfl
    have := hx.1.2
    rw [ask_kind, is_kind] at this
    cases hq : q.kind <;> simp_all

/-- A reply to a move. -/
theorem transfer_facts {tr : Trace} {w : W} {st : State} {ctx : Ctx} {id : Nat} {q : BankRequest} {r : BankReply}
    {s : Step} (hr : model.Run tr w) (h : Hist tr w) (hp : (id, q) ∈ w.pending)
    (hu : «on_bank» w.st q r ⟨[]⟩ = .ok (st, ctx)) (hs : s.did = .reply (ask q id) (BankReply.toValue r))
    (hk : q.kind = .Transfer) (hne : q.to ≠ q.account) :
    st.«today» = latestDay (tr ++ [s]) ∧ st.«page» = w.st.«page» ∧
    (∀ a : Account, Lists st.«today» (knownChanges (tr ++ [s]) a.toValue) (led st a)) ∧
    (∀ a : Account, isCertain (tr ++ [s]) a.toValue = true → Ready (led st a)) ∧
    (Sending st.«move» → ∃ q, q ∈ unanswered (tr ++ [s])) := by
  obtain ⟨_, hidle, _, _, ⟨hpage, _, htoday⟩, hno, hyes⟩ := transfer_ok hk hne hu
  have before : ∀ a : Account, isCertain (tr ++ [s]) a.toValue = true → Ready (led w.st a) := by
    intro a hc
    have hl := latestHistory_reply (tr := tr) (a := a) hs
    rw [if_neg (by simp [hk])] at hl
    refine h.certain a (certain_before hc hl ?_)
    intro q' hq' ha' hk' _ q'' r'' hd
    rw [hs] at hd; cases hd
    refine id_ne hr h hp hq' ha' ?_
    rintro rfl
    rw [ask_kind, is_kind, hk] at hk'; simp at hk'
  refine ⟨?_, hpage, fun a => ?_, fun a hc => ?_, fun hsend => absurd hsend hidle⟩
  · rw [latestDay_reply hs, htoday, h.day]; simp [hk]
  · rw [knownChanges_reply h.typed hs, htoday, ← h.day]
    cases ho : r.ok with
    | false => simp only [learnChanges, hk, ho, if_true]; exact (h.lists a).still (hno ho a)
    | true =>
      obtain ⟨b1, b2, m₁, m₂, r1, s1, r2, s2⟩ := hyes ho
      simp only [intMin, intMax] at b1 b2
      by_cases ha : q.account = a
      · subst ha
        have := ((h.lists q.account).record r1 (by omega) (by omega)).still s1
        simpa [learnChanges, hk, ho] using this
      · have hto : q.to = a := by
          revert ha hne; cases q.account <;> cases q.to <;> cases a <;> simp
        subst hto
        have := ((h.lists q.to).record r2 (by omega) (by omega)).still s2
        simpa [learnChanges, hk, ho, ha] using this
  · have hb := before a hc
    cases ho : r.ok with
    | false => exact (hno ho a).1.mpr hb
    | true =>
      obtain ⟨_, _, m₁, m₂, r1, s1, r2, s2⟩ := hyes ho
      by_cases ha : q.account = a
      · subst ha
        exact s1.1.mpr (by rw [Ready, (Proved.Ledger.record_adds _ _ _ _ r1).1]; exact hb)
      · have hto : q.to = a := by
          revert ha hne; cases q.account <;> cases q.to <;> cases a <;> simp
        subst hto
        exact s2.1.mpr (by rw [Ready, (Proved.Ledger.record_adds _ _ _ _ r2).1]; exact hb)

theorem hist_run {tr : Trace} {w : W} (hr : model.Run tr w) : Hist tr w := by
  induction hr with
  | @start w s hs =>
    simp only [Model.start, model, bind_ok, pure_ok] at hs
    obtain ⟨_, ⟨⟨st, ctx⟩, hi, rfl⟩, items, _, hs⟩ := hs
    obtain ⟨_, hidle, _⟩ := init_ok hi
    have hst : st.«page» = .Home ∧ st.«today» = 0 ∧ ∀ a, ¬ Ready (led st a) := by
      simp only [«init», bind_ok, pure_ok] at hi
      obtain ⟨_, _, _, _, c, hc, v, hv, t, _, hi⟩ := hi
      cases hi
      refine ⟨rfl, rfl, fun a hn => ?_⟩
      cases a
      · rw [Ready, show led _ Account.Checking = c from rfl, Proved.Ledger.no_ledger_status _ _ hc] at hn; cases hn
      · rw [Ready, show led _ Account.Savings = v from rfl, Proved.Ledger.no_ledger_status _ _ hv] at hn; cases hn
    obtain ⟨i1, i2, _⟩ := send_ids (w := ⟨st, [], 0⟩) st ctx.«bank» (by intro x hx; cases hx) (by intro x hx; cases hx)
    cases hs
    have hno : ¬ isReply { did := .launch, sent := (model.send ⟨st, [], 0⟩ st ctx.«bank»).2, screen := model.screen items } := by
      rintro ⟨_, _, e⟩; cases e
    refine ⟨typed_other (tr := []) (by intro s hs; cases hs) hno, hst.2.1, fun a hn => absurd hn (hst.2.2 a),
      fun a hc => ?_, fun _ => hst.1, i1, i2, past_other (tr := []) (n := 0) (by intro s hs; cases hs) (Nat.zero_le _) hno,
      fun h => absurd h hidle⟩
    have := certain_other (tr := []) hno hc
    simp [isCertain, latestHistory] at this
  | @tap tr w w' s pos hr ht ih =>
    simp only [Model.tap, bind_ok] at ht
    obtain ⟨items, _, ht⟩ := ht
    split at ht
    · simp only [pure_ok] at ht; cases ht
      have hno : ∀ l sc, ¬ isReply { did := .tap pos l, sent := [], screen := sc } := by
        rintro _ _ ⟨_, _, e⟩; cases e
      refine ⟨typed_other ih.typed (hno _ _), by rw [latestDay_other (hno _ _)]; exact ih.day,
        fun a => by rw [knownChanges_other (hno _ _)]; exact ih.lists a,
        fun a hc => ih.certain a (certain_other (hno _ _) hc), fun hh => ?_, ih.ids, ih.next,
        past_other ih.past (Nat.le_refl _) (hno _ _), fun h => ?_⟩
      · exact absurd rfl (hh _ (List.mem_append_right _ List.mem_cons_self) _ _)
      · obtain ⟨q, hq⟩ := ih.moving h
        exact ⟨q, unanswered_mono hq fun _ _ e => by cases e⟩
    · simp only [model, bind_ok, pure_ok] at ht
      obtain ⟨_, ⟨⟨st, ctx⟩, hu, rfl⟩, _, _, ht⟩ := ht
      cases ht
      exact hist_update ih hu rfl rfl
  | @answer tr w w' s k r hr _ ha ih =>
    simp only [Model.answer] at ha
    split at ha
    · rename_i id q hk
      simp only [model, bind_ok, pure_ok] at ha
      obtain ⟨_, ⟨⟨st, ctx⟩, hu, rfl⟩, _, _, ha⟩ := ha
      have hp := List.mem_of_getElem? hk
      have hd : s.did = .reply (ask q id) (BankReply.toValue r) := by cases ha; rfl
      have facts : st.«today» = latestDay (tr ++ [s]) ∧ st.«page» = w.st.«page» ∧
          (∀ a : Account, Lists st.«today» (knownChanges (tr ++ [s]) a.toValue) (led st a)) ∧
          (∀ a : Account, isCertain (tr ++ [s]) a.toValue = true → Ready (led st a)) ∧
          (Sending st.«move» → ∃ q, q ∈ unanswered (tr ++ [s])) := by
        by_cases hkind : q.kind = .Transfer
        · exact transfer_facts hr ih hp hu hd hkind ((inv_run hr).1.ne _ hp hkind)
        · exact news_facts hr ih hp hu hd hkind
      obtain ⟨f1, f2, f3, f4, f5⟩ := facts
      obtain ⟨i1, i2, i3⟩ := send_ids (w := { w with pending := w.pending.eraseIdx k }) st ctx.«bank»
        (fun x hx y hy => ih.ids x (List.mem_of_mem_eraseIdx hx) y (List.mem_of_mem_eraseIdx hy))
        (fun x hx => ih.next x (List.mem_of_mem_eraseIdx hx))
      have hlast : ∀ x ∈ tr ++ [s], ∀ q' r', x.did = .reply q' r' → x ∈ tr ∨ (q' = ask q id ∧ r' = BankReply.toValue r) := by
        intro x hx q' r' hx'
        rcases last_cases hx hx' with h | h
        · exact Or.inl h
        · rw [hd] at h; cases h; exact Or.inr ⟨rfl, rfl⟩
      cases ha
      refine ⟨?_, f1, f3, f4, fun hh => f2.trans (ih.home fun x hx => hh x (List.mem_append_left _ hx)), i1, i2, ?_, f5⟩
      · intro x hx q' r' hx'
        rcases hlast x hx q' r' hx' with h | ⟨rfl, rfl⟩
        · exact ih.typed x h q' r' hx'
        · exact ⟨_, _, _, rfl, rfl⟩
      · intro x hx q' r' hx'
        rcases hlast x hx q' r' hx' with h | ⟨rfl, rfl⟩
        · exact Nat.lt_of_lt_of_le (ih.past x h q' r' hx') i3
        · exact Nat.lt_of_lt_of_le (ih.next _ hp) i3
    · cases ha

end Bank.Proof.History
