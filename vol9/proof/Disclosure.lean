import Batch
/-! Private lists with a causally revealed prefix. Likelihood-ratio and
weighted contrasts. All parameters are probabilities or unnormalised masses. -/
namespace Recall
noncomputable section
open Finset
variable {I A B Ω : Type} [Fintype I] [Fintype A] [Fintype B] [Fintype Ω]

theorem weighted_contrast [DecidableEq I] (p : Ω → ℝ) (f : Ω → I → ℝ)
    (w : I → ℝ)
    (mom : ∀ i j, ∑ o, p o * (f o i * f o j) = if i=j then 1 else 0) :
    (∑ o, p o * (∑ i, w i * f o i)^2) = ∑ i, w i ^ 2 := by
  simp only [sq,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  have e (j : I) : (∑ o, p o * (w i*f o i * (w j*f o j))) =
      w i*w j * (if i=j then 1 else 0) := by
    rw [← mom, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp [e]

theorem weighted_row (w : I → ℝ) {top : ℝ} (ht : 0 ≤ top)
    (hw : ∀ i, 0 ≤ w i) (le : ∀ i, w i ≤ top) :
    (∑ i, w i ^ 2) / (∑ i, w i) ≤ top := by
  rcases (show 0 ≤ ∑ i, w i from sum_nonneg (fun i _ => hw i)).eq_or_lt with h|h
  · rw [← h, div_zero]
    exact ht
  apply (div_le_iff₀ h).2
  rw [mul_sum]
  exact sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (le i) (hw i)

theorem weighted_table (w : A → I → ℝ) {top q : ℝ}
    (ht : 0 ≤ top) (hw : ∀ a i, 0 ≤ w a i) (le : ∀ a i, w a i ≤ top)
    (hq : 1 ≤ q) (size : (Fintype.card A:ℝ)=q) :
    (q-1) * (∑ a, (∑ i, w a i ^ 2) / (∑ i, w a i)) ≤ q*(q-1)*top := by
  have e := sum_le_sum (s:=univ) fun a _ => weighted_row (w a) ht (hw a) (le a)
  rw [sum_const,card_univ,nsmul_eq_mul,size] at e
  linarith [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hq)]

theorem reference_correct [DecidableEq I] (π : Ω → ℝ)
    (norm : ∑ o, π o = 1) (guess : Ω → I) :
    (∑ o, ∑ i : I, if guess o=i then π o / (Fintype.card I:ℝ) else 0)
       = 1 / (Fintype.card I:ℝ) := by
  simp only [sum_ite_eq,mem_univ,ite_true]
  simp only [div_eq_mul_inv, ← sum_mul,norm]

theorem guess_bound (p ref : Ω → ℝ) (ok : Ω → Prop) [DecidablePred ok]
    {L m : ℝ} (nr : ∀ o, 0 ≤ ref o) (hL : 0 ≤ L)
    (base : (∑ o, if ok o then ref o else 0) ≤ m) :
    (∑ o, if ok o then p o else 0) ≤
      (∑ o, if L * ref o ≤ p o then p o else 0) + L*m := by
  have pt (o : Ω) : (if ok o then p o else 0) ≤
      (if L * ref o ≤ p o then p o else 0) + L*(if ok o then ref o else 0) := by
    have h := mul_nonneg hL (nr o)
    split_ifs <;> linarith
  have e := sum_le_sum (s:=univ) fun o _ => pt o
  rw [sum_add_distrib,← mul_sum] at e
  exact e.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left base hL))

theorem history_train_bound (C g : A → ℝ) {q z p D ε : ℝ}
    (hq : 1 ≤ q) (est : ∀ i, C i ≤ q*(q-1)*g i) (guess : ∀ i, g i ≤ z)
    (risk : D^2 ≤ 4*p^2*(∑ i, C i))
    (tail : 4*p^2*((Fintype.card A:ℝ)*(q*(q-1)*z)) ≤ ε^2) (eps : 0 ≤ ε) :
    D ≤ ε := by
  have p0 : 0 ≤ q*(q-1) := mul_nonneg (by linarith) (by linarith)
  have e := sum_le_sum (s:=univ) fun i _ =>
    (est i).trans (mul_le_mul_of_nonneg_left (guess i) p0)
  rw [sum_const,card_univ,nsmul_eq_mul] at e
  have f := risk.trans ((mul_le_mul_of_nonneg_left e (show 0 ≤ 4*p^2 by positivity)).trans tail)
  nlinarith

theorem reveal_interpolation {θ J Jmin : ℝ} (pos : 0 ≤ θ) (he : Jmin ≤ J) :
    4+θ*(Jmin-4) ≤ (1-θ)*4+θ*J := by
  linarith [mul_le_mul_of_nonneg_left he pos]

end
end Recall
