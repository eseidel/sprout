module
public import apps.bank.M.Ledger

/-! # What the ledger module promises its callers

All that code and proofs outside `ledger.sprout` can know about it. Each `def` is a
statement; the build has Lean prove it (tools/lean/gate.py). Add to these, never weaken. -/

@[expose] public section
namespace Bank.Spec.Ledger

/-- The account's balance is known, and it is `n`. -/
def Holds (l : Ledger) (n : Int) : Prop := «status» l = .ok .Ready ∧ «balance» l = .ok n

/-- The balance a history reports: the opening balance plus every transaction. -/
def told (r : BankReply) : Int := r.opening + (r.txns.map (·.amount)).sum

/-- A new ledger has the status it was given. -/
def no_ledger_status : Prop := ∀ s l, «no_ledger» s = .ok l → «status» l = .ok s

/-- While it is being asked for again, an account has no balance. -/
def reloading_status : Prop := ∀ l l', «reloading» l = .ok l' → «status» l' = .ok .Loading

/-- Asking for updates again changes no balance. -/
def resumed_holds : Prop := ∀ l l' n, «resumed» l = .ok l' → Holds l' n → Holds l n

/-- After a reply, a known balance is what the bank just said, or, if a Watch failed, what
it was before. -/
def received_holds : Prop := ∀ old kind reply moving l n,
  «received» old kind reply moving = .ok l → Holds l n →
    (reply.ok = true ∧ n = told reply) ∨ (reply.ok = false ∧ kind = .Watch ∧ Holds old n)

/-- Recording a transfer changes the balance by exactly its amount. -/
def record_holds : Prop := ∀ l day amount l' n,
  «record» l day amount = .ok l' → Holds l' n → Holds l (n - amount)

/-! ## The transactions -/

/-- An entry, as the bank would report it: its day and amount. -/
def row (e : Entry) : Int × Int := (e.day, e.amount)

/-- Asking for updates again changes nothing that can be seen. -/
def resumed_keeps : Prop := ∀ l l', «resumed» l = .ok l' →
  «status» l' = «status» l ∧ «entries» l' = «entries» l

/-- Recording a transfer adds one entry, and changes no other. -/
def record_adds : Prop := ∀ l day amount l', «record» l day amount = .ok l' →
  «status» l' = «status» l ∧ ∃ es e, «entries» l = .ok es ∧ «entries» l' = .ok (es ++ [e]) ∧
    row e = (day, amount)

/-- After a reply, a known account lists just what the bank sent, none of it from after the
bank's day, or, if a Watch failed, what it did before. -/
def received_entries : Prop := ∀ old kind reply moving l es,
  «received» old kind reply moving = .ok l → «status» l = .ok .Ready → «entries» l = .ok es →
    (reply.ok = true ∧ (es.map row).Perm (reply.txns.map fun t => (t.day, t.amount)) ∧
      ∀ e ∈ es, e.day ≤ reply.today ∧ -9999999 ≤ e.amount ∧ e.amount ≤ 9999999) ∨
    (reply.ok = false ∧ kind = .Watch ∧ «status» old = .ok .Ready ∧ «entries» old = .ok es)

/-- A history nobody could doubt: nothing in it is from outside its 30 days, it isn't
overdrawn, and all its amounts together are no more than $9,999,999. -/
def Sound (r : BankReply) : Prop :=
  r.ok = true ∧ 0 ≤ r.today ∧ 0 ≤ told r ∧
  (∀ t ∈ r.txns, 0 ≤ t.day ∧ r.today - 29 ≤ t.day ∧ t.day ≤ r.today) ∧
  (r.opening.natAbs : Int) + (r.txns.map fun t => (t.amount.natAbs : Int)).sum ≤ 9999999

/-- Such a history makes the account known, if no transfer was under way. -/
def received_sound : Prop := ∀ old kind reply l,
  «received» old kind reply false = .ok l → Sound reply → «status» l = .ok .Ready

/-- A failed Watch leaves a known account known. -/
def received_failed_watch : Prop := ∀ old reply moving l,
  «received» old .Watch reply moving = .ok l → reply.ok = false → «status» old = .ok .Ready →
    «status» l = .ok .Ready

/-- An account as of a day lists its entries from the 30 days ending then, in order. -/
def as_of_lists : Prop := ∀ l day l', «as_of» l day = .ok l' →
  «status» l' = «status» l ∧ «ledger_day» l' = .ok day ∧
    ∃ es, «entries» l = .ok es ∧ «entries» l' = .ok (es.filter fun e => day - 29 ≤ e.day)

end Bank.Spec.Ledger
