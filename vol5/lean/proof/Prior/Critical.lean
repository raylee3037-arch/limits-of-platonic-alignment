import SpectralWindow

/-! A frame with k+1 columns contains a unit combination orthogonal to the
first k right singular directions. This gives the worst-direction threshold. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {k m : ℕ}

theorem critical_input (T : E →ₗ[ℝ] F) {u : Fin (k+1) → E} (hu : Orthonormal ℝ u) :
    ∃ a : Vec (k+1), ‖a‖ = 1 ∧ ‖T (synth u a)‖ ≤ T.singularValues k := by
  have hE : k+1 ≤ finrank ℝ E := by simpa using hu.linearIndependent.fintype_card_le_finrank
  let e := Fin.castLEEmb (Nat.le_of_succ_le hE)
  let M : Vec (k+1) →ₗ[ℝ] Fin k → ℝ :=
    LinearMap.pi fun i => (innerₛₗ ℝ (eig T (e i))).comp (synth u)
  have hc : M.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp [Vec])
  obtain ⟨b,hb,hb'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
  let a := ‖b‖⁻¹ • b
  have ha : ‖a‖ = 1 := by
    unfold a
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀
      (norm_ne_zero_iff.mpr hb')]
  have hz : M a = 0 := M.mem_ker.mp (M.ker.smul_mem _ hb)
  let x := synth u a
  have hx : ‖x‖ = 1 := (synth_norm hu a).trans ha
  have zero (i : Fin (finrank ℝ E)) (hi : i.val < k) : ⟪eig T i,x⟫_ℝ = 0 :=
    congrFun hz ⟨i,hi⟩
  refine ⟨a,ha,le_of_sq_le_sq ?_ (T.singularValues_nonneg _)⟩
  change ‖T x‖ ^ 2 ≤ _
  rw [energy_expansion]
  calc
    _ ≤ ∑ i : Fin (finrank ℝ E), T.singularValues k ^ 2 * ⟪eig T i,x⟫_ℝ^2 := by
      apply sum_le_sum
      intro i _
      by_cases hi : i.val < k
      · simp [zero i hi]
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (T.singularValues_nonneg _)
          (T.singularValues_antitone (not_lt.mp hi)) _) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      have he := bessel (eig T).orthonormal x
      rw [hx,one_pow] at he
      exact mul_le_of_le_one_right (sq_nonneg _) he

theorem critical_score (T : E →ₗ[ℝ] F) {u : Fin (k+1) → E} {v : Fin (k+1) → F}
    (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) :
    ∃ a : Vec (k+1), ‖a‖ = 1 ∧ ⟪T (synth u a),synth v a⟫_ℝ ≤ T.singularValues k := by
  obtain ⟨a,ha,h⟩ := critical_input T hu
  refine ⟨a,ha,(real_inner_le_norm _ _).trans ?_⟩
  rw [synth_norm hv,ha,mul_one]
  exact h

theorem diagonal_score (T : E →ₗ[ℝ] F) {u : Fin m → E} {v : Fin m → F}
    (hv : Orthonormal ℝ v) (he : ∀ i, T (u i) = T.singularValues i • v i) (a : Vec m) :
    ⟪T (synth u a),synth v a⟫_ℝ = ∑ i : Fin m, T.singularValues i * (a i)^2 := by
  rw [synth_apply,synth_apply,map_sum,sum_inner]
  apply sum_congr rfl
  intro i _
  rw [map_smul,he,real_inner_smul_left,real_inner_smul_left,hv.inner_right_fintype]
  ring

theorem uniform_score (T : E →ₗ[ℝ] F) {u : Fin (k+1) → E} {v : Fin (k+1) → F}
    (hv : Orthonormal ℝ v) (he : ∀ i, T (u i) = T.singularValues i • v i)
    {a : Vec (k+1)} (ha : ‖a‖ = 1) :
    T.singularValues k ≤ ⟪T (synth u a),synth v a⟫_ℝ := by
  rw [diagonal_score T hv he]
  have h : ∑ i, (a i)^2 = 1 := by
    simp only [sq,← inner_coords,real_inner_self_eq_norm_sq,ha,one_mul]
  calc
    _ = T.singularValues k * ∑ i, (a i)^2 := by rw [h,mul_one]
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (T.singularValues_antitone (Nat.le_of_lt_succ i.isLt)) (sq_nonneg _)

end
end Approx
