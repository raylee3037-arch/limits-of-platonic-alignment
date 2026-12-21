import GainBudget
/-! Sharp conditional entropy price for a set of distinct real probes,
including the constant. The spectrum-to-probe selection is separate. -/
namespace Recall
noncomputable section
open Finset Real
variable {M : Type} [Fintype M]

theorem chord {x K : ℝ} (hx : 1 ≤ x) (hk : x ≤ K) :
    (x-1)*log K ≤ (K-1)*log x := by
  have h : 0 < x := by linarith
  have a := mul_le_mul_of_nonneg_left (log_tangent one_pos h) (sub_nonneg.2 hk)
  have b := mul_le_mul_of_nonneg_left (log_tangent (h.trans_le hk) h) (sub_nonneg.2 hx)
  rw [log_one] at a
  have c : (K-x)*(1/x-1)+(x-1)*(K/x-1)=0 := by field_simp; ring
  linarith only [a,b,c]

theorem one_cell_price {x K p : ℝ} (hx : 1 ≤ x) (hk : x ≤ K)
    (hp : 0 < p) (h : p*x ≤ 1) :
    (x-1)*log K ≤ (K-1)*(-log p) := by
  have e : log x ≤ -log p := by
    rw [← log_inv]
    apply Real.log_le_log (by linarith)
    rw [← one_div, le_div_iff₀ hp, mul_comm]
    exact h
  exact (chord hx hk).trans (mul_le_mul_of_nonneg_left e (by linarith))

theorem sharp_private_cost (p a x : M → ℝ) {K g : ℝ}
    (hp : ∀ i, 0 ≤ p i) (norm : ∑ i, p i=1)
    (ha : ∀ i, 0 < a i) (hk : 1 < K)
    (low : ∀ i, 1 ≤ x i) (up : ∀ i, x i ≤ K)
    (cell : ∀ i, a i*x i ≤ 1)
    (gain : 1+(K-1)*g^2 ≤ ∑ i, p i*x i) :
    g^2 * log K ≤ -∑ i, p i*log (a i) := by
  have e := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left
    (one_cell_price (low i) (up i) (ha i) (cell i)) (hp i))
  have l (i) : p i * ((x i-1)*log K) = (p i*x i-p i)*log K := by ring
  have r (i) : p i * ((K-1)*(-log (a i))) = (K-1)*(-(p i*log (a i))) := by ring
  simp only [l,r,← sum_mul,← mul_sum,sum_sub_distrib,sum_neg_distrib,norm] at e
  apply le_of_mul_le_mul_left _ (sub_pos.2 hk)
  have t := mul_le_mul_of_nonneg_right gain (log_nonneg hk.le)
  linarith only [e,t]

theorem independent_cell {A S : Type} [Fintype A] [Fintype S] (p : S → ℝ) (v : S → A → ℝ)
    (N : ℝ) (hp : ∀ i, 0 ≤ p i) (hv : ∀ i a, 0 ≤ v i a)
    (norm : ∀ i, ∑ a, v i a = 1)
    (uniform : ∀ a, (∑ i, p i*v i a)*N=1)
    (hN : 0 ≤ N) (i : S) :
    p i * (N * coll (v i)) ≤ 1 := by
  have e (a) : p i * v i a ≤ ∑ j, p j*v j a :=
    single_le_sum (f:=fun j => p j*v j a)
      (fun j _ => mul_nonneg (hp j) (hv j a)) (mem_univ i)
  unfold coll
  simp only [mul_sum]
  apply le_trans _ (norm i).le
  apply sum_le_sum
  intro a _
  have h := (mul_le_mul_of_nonneg_right (e a) hN).trans_eq (uniform a)
  linarith only [mul_le_mul_of_nonneg_right h (hv i a)]

theorem private_peak (p a x : M → ℝ) {K g b : ℝ}
    (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, 0 < a i)
    (cell : ∀ i, a i*x i ≤ 1) (count : ∑ i, p i/a i ≤ b)
    (gain : 1+(K-1)*g^2 ≤ ∑ i, p i*x i) :
    1+(K-1)*g^2 ≤ b := by
  refine gain.trans ((sum_le_sum (fun i _ => ?_)).trans count)
  rw [le_div_iff₀ (ha i)]
  linarith only [mul_le_mul_of_nonneg_left (cell i) (hp i)]

end
end Recall
