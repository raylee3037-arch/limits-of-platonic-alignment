import Information
/-! Candidate lists. Each occupied row consists of d independent uniform
future labels, so its centered unit contrasts have identity second moments
over the d positions. The expectation calculation needs only those moments. -/
namespace Recall
noncomputable section
open Finset Real
variable {I R Ω : Type} [Fintype I] [Fintype R] [Fintype Ω]

theorem contrast_noise [DecidableEq I] (p : Ω → ℝ) (f : Ω → I → ℝ)
    (mom : ∀ i j, ∑ w, p w * (f w i * f w j) = if i=j then 1 else 0) :
    (∑ w, p w * (∑ i, f w i)^2) = (Fintype.card I:ℝ) := by
  simp only [sq,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  have step (i : I) : ∑ w, ∑ j, p w * (f w i * f w j)=1 := by
    rw [sum_comm]
    simp [mom]
  simp [step]

theorem conditional_list [DecidableEq I] (p : Ω → ℝ) (f : R → Ω → I → ℝ)
    (mom : ∀ r i j, ∑ w, p w * (f r w i * f r w j) = if i=j then 1 else 0)
    (hd : 0 < (Fintype.card I : ℝ)) {M : ℝ} (hm : 0 < M) :
    ((Fintype.card I:ℝ)/M) * (∑ w, p w *
      ∑ r, ((∑ i, f r w i) / (Fintype.card I:ℝ))^2) = (Fintype.card R:ℝ)/M := by
  have step (r : R) : (∑ w, p w * ((∑ i, f r w i) / (Fintype.card I:ℝ))^2) =
      (Fintype.card I:ℝ) / (Fintype.card I:ℝ)^2 := by
    simp only [div_pow]
    simp only [div_eq_mul_inv, ← mul_assoc, ← sum_mul]
    rw [contrast_noise p (f r) (mom r)]
  conv_lhs =>
    rhs
    arg 2
    ext w
    rw [mul_sum]
  rw [sum_comm]
  simp only [step,sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem list_total {q M : ℝ} (cost : R → ℝ)
    (hq : (Fintype.card R:ℝ)=q) (row : ∀ i, cost i ≤ (q-1)/M) :
    ∑ i, cost i ≤ q*(q-1)/M := by
  have e := sum_le_sum (s:=univ) (fun i _ => row i)
  rw [sum_const,card_univ,nsmul_eq_mul,hq,← mul_div_assoc] at e
  exact e

theorem batch_two_directions (p a z : Ω → ℝ) {q C : ℝ}
    (hq : 0 < q) (hc : 0 ≤ C) (hp : ∀ i, 0 ≤ p i) (norm : ∑ i, p i=1)
    (ha : ∀ i, 0 < a i) (hz : ∀ i, 0 < z i)
    (avg : ∑ i, p i * (a i + z i) ≤ 2*((1+C)/q)) :
    2*log q-2*log (1+C) ≤ -∑ i, p i*(log (a i) + log (z i)) := by
  let t := (1+C)/q
  have ht : 0 < t := by unfold t; positivity
  have step (i : Ω) : p i*(log (a i) + log (z i)) ≤
      (p i*(a i + z i))/t + p i*(2*log t-2) := by
    have e := mul_le_mul_of_nonneg_left
      (add_le_add (log_tangent (ha i) ht) (log_tangent (hz i) ht)) (hp i)
    simp only [div_eq_mul_inv] at e ⊢
    linarith only [e]
  have g := sum_le_sum (s:=univ) (fun i _ => step i)
  have e : (∑ i, p i * (a i+z i))/t ≤ 2 := (div_le_iff₀ ht).2 avg
  simp only [sum_add_distrib,div_eq_mul_inv,← sum_mul,norm] at g
  rw [div_eq_mul_inv] at e
  have logt : log t = log (1+C)-log q := log_div (by positivity) hq.ne'
  linarith only [g,e,logt]

theorem list_suffices {p C q M ε D : ℝ}
    (e0 : 0 ≤ ε) (hm : 0 < M) (cost : C*M ≤ q*(q-1))
    (capacity : 4*p^2*q^2 ≤ M*ε^2) (hq : 1 ≤ q) (risk : D^2 ≤ 4*p^2*C) :
    D ≤ ε := by
  have e : C*M ≤ q^2 := by nlinarith only [cost,hq]
  have k := mul_le_mul_of_nonneg_left e (show 0 ≤ 4*p^2 by positivity)
  have le : D^2 ≤ ε^2 := by
    apply le_of_mul_le_mul_right _ hm
    linarith only [k, capacity,mul_le_mul_of_nonneg_right risk hm.le]
  nlinarith

end
end Recall
