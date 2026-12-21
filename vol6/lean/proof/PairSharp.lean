import Principal
/-! Exact attainable budget in principal coordinates, and the greedy dual. -/
namespace Stable
noncomputable section
open Matrix Finset
variable {I J : Type} [Fintype I] [Fintype J]
variable [DecidableEq I] [DecidableEq J]

theorem mirror_equal (x : I → ℝ) (b : J → ℝ) :
    plusProfile 1 x b = minusProfile 1 x b := by
  funext k
  unfold plusProfile minusProfile
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : k = Sum.inl i
  · subst k
    simp
  simp [Matrix.one_apply,h]

theorem mirror_trace (p : Axes I J → ℝ) {x : I → ℝ}
    (h : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (b : J → ℝ) :
    leadingSum p b - p ⬝ᵥ plusProfile 1 x b = pairCost p x / 2 := by
  have u : sqMatrix (1 : Matrix (Axes I J) (Axes I J) ℝ) = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [sqMatrix,Matrix.one_apply,hij]
  have e := congrArg (fun f => p ⬝ᵥ f) (joint_profile 1 h b)
  rw [u,one_mulVec,dotProduct_add,diagonal_trace,← mirror_equal] at e
  linarith

theorem pair_iff_budget {p : Axes I J → ℝ} {b : J → ℝ}
    {x : I → ℝ} (h : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (order : Monovary p (envelopeWeights x b)) (ε : ℝ) :
    (∃ R ∈ orthogonalGroup (Axes I J) ℝ,
      leadingSum p b - p ⬝ᵥ plusProfile R x b ≤ ε ∧
      leadingSum p b - p ⬝ᵥ minusProfile R x b ≤ ε) ↔ pairCost p x ≤ 2*ε := by
  constructor
  · rintro ⟨R,r,u,v⟩
    linarith only [pair_budget r h order u v]
  intro a
  refine ⟨1, (orthogonalGroup _ _).one_mem,?_⟩
  rw [← mirror_equal,mirror_trace p h]
  exact ⟨by linarith,by linarith⟩

omit [DecidableEq I] in
theorem dual_cost (g : I → ℝ) {x : I → ℝ} (h : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (v : ℝ) : v*(∑ i, x i) ≤ (∑ i, g i*x i) + ∑ i, max (v-g i) 0 := by
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases le_total (g i) v with a|a
  · rw [max_eq_left (by linarith)]
    linarith only [mul_le_mul_of_nonneg_left (h i).2 (sub_nonneg.mpr a)]
  rw [max_eq_right (by linarith)]
  linarith only [mul_le_mul_of_nonneg_right a (h i).1]

omit [DecidableEq I] in
theorem greedy_optimal {g x y : I → ℝ} (h : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    {v : ℝ} (p : 0 < v) (lo : ∀ i, g i < v → y i = 1)
    (hi : ∀ i, v < g i → y i = 0)
    (budget : ∑ i, g i*x i ≤ ∑ i, g i*y i) :
    ∑ i, x i ≤ ∑ i, y i := by
  have e : v*(∑ i, y i) = (∑ i, g i*y i) + ∑ i, max (v-g i) 0 := by
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (g i) v with a|a|a
    · rw [lo i a,max_eq_left (by linarith)]; ring
    · rw [a,sub_self,max_self,add_zero]
    rw [hi i a,max_eq_right (by linarith)]; ring
  exact le_of_mul_le_mul_left (by linarith only [dual_cost g h v,e,budget]) p

omit [DecidableEq I] in
theorem first_angle_price {g x : I → ℝ} (h : ∀ i, 0 ≤ g i ∧ 0 ≤ x i)
    {i : I} (full : x i = 1) : g i ≤ ∑ j, g j*x j := by
  have q := Finset.single_le_sum (f := fun j => g j*x j)
    (fun j _ => mul_nonneg (h j).1 (h j).2) (Finset.mem_univ i)
  simpa [full] using q

end
end Stable
