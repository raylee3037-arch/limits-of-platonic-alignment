import Triangle
import Mathlib.Tactic.IntervalCases

/-! A balanced choice must persist across positive pairs. At the
first price of two private states the match probability must exceed
4/5. Single-state addresses restrict how much this can happen. -/
namespace Suspension
noncomputable section
open Finset
variable {U : Type} [Fintype U]

theorem range_variance {a : U → ℝ} (mass : ∑ i, a i=1) (nn : ∀ i, 0≤a i)
    {f : U → ℝ} (mean : ∑ i, a i * f i=0)
    {u v : ℝ} (range : ∀ i, u-v ≤ f i ∧ f i ≤ u+v) :
    (∑ i, a i*f i^2) ≤ v^2-u^2 := by
  have h (i) : a i*(f i)^2 ≤ (2*u)*(a i*f i) + a i*(v^2-u^2) := by
    have t : f i ^ 2 ≤ 2*u*f i + (v^2-u^2) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (range i).1) (sub_nonneg.mpr (range i).2)]
    linarith [mul_le_mul_of_nonneg_left t (nn i)]
  have z := sum_le_sum (s:=univ) fun i _ => h i
  rw [sum_add_distrib,← mul_sum,← sum_mul,mean,mass] at z
  linarith

theorem must_persist {c k : ℝ} (lb : 3/10≤k) (force : k<3/8*c) :
    4/5<c := by linarith

theorem persistent_bit {c k : ℝ} (h : 4/5<c) (readable : 2*c-1≤k)
    (force : k<3/8*c) : False := by linarith

theorem one_address {a : U → ℝ} (mass : ∑ i, a i=1) (nn : ∀ i, 0≤a i)
    {f : U → ℝ} (mean : ∑ i, a i * f i=0)
    {d : ℝ} (hard : d^2=1)
    (range : ∀ i, d/10-9/10 ≤ f i ∧ f i ≤ d/10+9/10) :
    (1+3/4*(∑ i, a i*f i^2))/2 ≤ 4/5 := by
  linarith [range_variance mass nn mean range]

theorem two_addresses {a : U → ℝ} (mass : ∑ i, a i=1) (nn : ∀ i, 0≤a i)
    {f : U → ℝ} (mean : ∑ i, a i * f i=0) {d : ℝ}
    (range : ∀ i, d-8/10 ≤ f i ∧ f i ≤ d+8/10) :
    (1+3/4*(∑ i, a i*f i^2))/2 ≤ 37/50 := by
  linarith [range_variance mass nn mean range,sq_nonneg d]

theorem singleton_count {n : Fin 10 → ℕ} (pos : ∀ j, 1 ≤ n j)
    (small : ∑ j, n j < 20) : ∃ j, n j=1 := by
  by_contra! h
  have z := sum_le_sum (s:=univ) fun j _ => (show 2≤n j by have := h j; have := pos j;omega)
  simp at z
  omega

theorem two_singletons {n : Fin 10 → ℕ} (pos : ∀ j, 1 ≤ n j)
    (small : ∑ j, n j < 19) : ∃ j k, j≠k ∧ n j=1 ∧ n k=1 := by
  obtain ⟨j,hj⟩ := singleton_count pos (by omega)
  by_contra! h
  have t (k) : 2 ≤ n k + if k=j then 1 else 0 := by
    by_cases e : k=j
    · simp [e,hj]
    rw [ite_eq_right e]
    have := h j k (Ne.symm e) hj
    have := pos k
    omega
  have z := sum_le_sum (s:=univ) fun k _ => t k
  simp [sum_add_distrib] at z
  omega

theorem delayed_product {e b : ℕ} (cap : 19≤e*b) (priv : 2≤b) :
    (20≤e*b ∧ 2≤b) ∨ (19≤e*b ∧ 19≤b) := by
  rcases le_or_gt 20 (e*b) with h|h
  · exact Or.inl ⟨h,priv⟩
  right
  refine ⟨cap,?_⟩
  by_contra! t
  interval_cases b <;> omega

theorem three_schedules :
    (3/10:ℝ)<3/8*(7/8) ∧ 3/20<3/8*(1/2:ℝ) ∧
    (1+(3/4:ℝ)*(9/10)^2)/2=643/800 ∧
    (3/8:ℝ)*(643/800)-3/10=9/6400 ∧ (3/8:ℝ)*(1/2)<3/10 := by
  norm_num

end
end Suspension
