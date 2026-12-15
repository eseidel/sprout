module
public import apps.bank.M.Transfer

/-! # What the transfer module promises its callers

All that code and proofs outside `transfer.sprout` can know about it. Add to these, never
weaken. -/

@[expose] public section
namespace Bank.Spec.Transfer

/-- A move is under way. -/
def Sending (t : Transfer) : Prop := «stage» t = .ok .Sending

def no_transfer_idle : Prop := ∀ t, «no_transfer» = .ok t → ¬ Sending t

/-- What may be sent: something, no more than the account holds, and not while another move
is under way. -/
def can_send_means : Prop := ∀ t held, «can_send» t held = .ok true →
  ¬ Sending t ∧ ∃ n, «amount» t = .ok n ∧ 0 < n ∧ n ≤ held

/-- The request moves the chosen amount from the source to the other account. -/
def order_means : Prop := ∀ t q, «order» t = .ok q →
  q.kind = .Transfer ∧ «source» t = .ok q.account ∧ «amount» t = .ok q.amount ∧ q.to ≠ q.account

def sent_sending : Prop := ∀ t t', «sent» t = .ok t' → Sending t'

def answered_idle : Prop := ∀ t ok t', «answered» t ok = .ok t' → ¬ Sending t'

/-! Nothing else starts a move or ends one. -/

def opened_stage : Prop := ∀ t a t', «opened» t a = .ok t' → (Sending t' ↔ Sending t)
def again_stage : Prop := ∀ t t', «again» t = .ok t' → (Sending t' ↔ Sending t)
def finished_stage : Prop := ∀ t t', «finished» t = .ok t' → (Sending t' ↔ Sending t)
def swapped_stage : Prop := ∀ t held t', «swapped» t held = .ok t' → (Sending t' ↔ Sending t)
def with_more_stage : Prop := ∀ t n held t', «with_more» t n held = .ok t' → (Sending t' ↔ Sending t)
def with_all_stage : Prop := ∀ t held t', «with_all» t held = .ok t' → (Sending t' ↔ Sending t)
def with_none_stage : Prop := ∀ t t', «with_none» t = .ok t' → (Sending t' ↔ Sending t)

end Bank.Spec.Transfer
