module
import all apps.bank.M.Transfer
import Sprout.Lemmas
public import apps.bank.specs.Transfer

public section
namespace Bank.Proof.Transfer
open Sprout Sprout.Clean Sprout.Lemmas Bank.Spec.Transfer

theorem no_transfer_idle : Spec.Transfer.no_transfer_idle := by
  intro t h
  simp only [«no_transfer», pure_ok] at h
  subst h; simp [Sending, «stage», pure, Except.pure]

theorem can_send_means : Spec.Transfer.can_send_means := by
  intro t held h
  simp only [«can_send», «most_movable», bind_ok, pure_ok] at h
  simp only [Sending, «stage», «amount», pure_ok]
  grind

theorem order_means : Spec.Transfer.order_means := by
  intro t q h
  simp only [«order», «other», bind_ok, pure_ok] at h
  simp only [«source», «amount», pure_ok]
  grind [pure_ok]

theorem sent_sending : Spec.Transfer.sent_sending := by
  intro t t' h; simp only [«sent», pure_ok] at h; subst h; rfl

theorem answered_idle : Spec.Transfer.answered_idle := by
  intro t ok t' h
  cases ok <;> simp [«answered», pure, Except.pure] at h <;> subst h <;> simp [Sending, «stage», pure, Except.pure]

theorem again_stage : Spec.Transfer.again_stage := by
  intro t t' h
  simp only [«again»] at h
  simp only [Sending, «stage», pure_ok]
  grind [pure_ok]

theorem opened_stage : Spec.Transfer.opened_stage := by
  intro t a t' h
  simp only [«opened»] at h
  simp only [Sending, «stage», pure_ok]
  grind [pure_ok]

theorem finished_stage : Spec.Transfer.finished_stage := by
  intro t t' h
  simp only [«finished», bind_ok] at h
  obtain ⟨u, hu, h⟩ := h
  rw [← again_stage t u hu]
  simp only [Sending, «stage», pure_ok]
  grind [pure_ok]

theorem swapped_stage : Spec.Transfer.swapped_stage := by
  intro t held t' h
  simp only [«swapped», bind_ok, pure_ok] at h
  simp only [Sending, «stage», pure_ok]
  grind

theorem with_more_stage : Spec.Transfer.with_more_stage := by
  intro t n held t' h
  simp only [«with_more», bind_ok, pure_ok] at h
  simp only [Sending, «stage», pure_ok]
  grind

theorem with_all_stage : Spec.Transfer.with_all_stage := by
  intro t held t' h
  simp only [«with_all», bind_ok, pure_ok] at h
  simp only [Sending, «stage», pure_ok]
  grind

theorem with_none_stage : Spec.Transfer.with_none_stage := by
  intro t t' h
  simp only [«with_none», pure_ok] at h
  simp only [Sending, «stage», pure_ok]
  grind

end Bank.Proof.Transfer
