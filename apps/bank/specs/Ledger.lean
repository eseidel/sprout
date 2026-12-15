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

end Bank.Spec.Ledger
