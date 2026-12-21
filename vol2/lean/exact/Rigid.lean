import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Matched representations. Orthogonal means O(m), including reflections.
No whiteness, spanning assumption or rank assumption is needed here. -/
namespace Align
noncomputable section
open Finset
open scoped InnerProductSpace

abbrev Vec (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Rotation (m : ℕ) := Vec m ≃ₗᵢ[ℝ] Vec m

variable {S : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A factor isometry is well-defined since the two synthesis maps have equal norms. -/
theorem match_maps [FiniteDimensional ℝ E] {D : Type} [AddCommGroup D] [Module ℝ D]
    (u v : D →ₗ[ℝ] E) (h : ∀ a, ‖u a‖ = ‖v a‖) :
    ∃ Q : E ≃ₗᵢ[ℝ] E, ∀ a, u a = Q (v a) := by
  obtain ⟨s,hs⟩ := v.rangeRestrict.exists_rightInverse_of_surjective v.range_rangeRestrict
  have hv (z : v.range) : v (s z) = z.val :=
    congrArg Subtype.val (LinearMap.congr_fun hs z)
  let L : v.range →ₗᵢ[ℝ] E :=
    { toLinearMap := u.comp s
      norm_map' := by
        intro z
        change ‖u (s z)‖ = ‖z.val‖
        rw [h,hv] }
  refine ⟨L.extend.toLinearIsometryEquiv rfl, fun a => ?_⟩
  rw [LinearIsometry.toLinearIsometryEquiv_apply]
  change u a = L.extend (v.rangeRestrict a).val
  rw [L.extend_apply]
  change u a = u (s (v.rangeRestrict a))
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, h, map_sub, hv]
  change ‖v a - v a‖ = 0
  simp

/-- The *labelled sample* Gram matrix is a complete invariant of a fixed pair. -/
theorem rotation_iff_gram [FiniteDimensional ℝ E] [Fintype S] (x y : S → E) :
    (∃ Q : E ≃ₗᵢ[ℝ] E, ∀ s, x s = Q (y s)) ↔
      ∀ s t, ⟪x s, x t⟫_ℝ = ⟪y s, y t⟫_ℝ := by
  classical
  constructor
  · rintro ⟨Q, h⟩ s t
    rw [h,h,Q.inner_map_map]
  intro h
  have hn (a : S → ℝ) :
      ‖Fintype.linearCombination ℝ x a‖ = ‖Fintype.linearCombination ℝ y a‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [Fintype.linearCombination_apply, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, h]
  obtain ⟨Q,hQ⟩ := match_maps _ _ hn
  refine ⟨Q, fun s => ?_⟩
  simpa [Fintype.linearCombination_apply, ite_smul] using hQ (fun t => if s = t then 1 else 0)

/-- Agreement on a common list of states is simultaneous, with one frame per view. -/
theorem simultaneous_iff_gram [FiniteDimensional ℝ E] [Fintype S] {M : Type} (i₀ : M)
    (v : M → S → E) :
    (∃ (h : S → E) (Q : M → E ≃ₗᵢ[ℝ] E), ∀ i s, v i s = Q i (h s)) ↔
      ∀ i s t, ⟪v i s, v i t⟫_ℝ = ⟪v i₀ s, v i₀ t⟫_ℝ := by
  constructor
  · rintro ⟨h,Q,e⟩ i s t
    simp only [e, LinearIsometryEquiv.inner_map_map]
  intro h
  choose Q hQ using fun i => (rotation_iff_gram (v i) (v i₀)).mpr (h i)
  exact ⟨v i₀,Q,hQ⟩

end
end Align
