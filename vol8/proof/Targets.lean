import Plane

/-! Obtain the principal frame from the two given subspaces and return
both sharp radii, including tied or coincident relations. -/
namespace Relations
noncomputable section
open Finset Align Approx Module
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ}

def compareSpaces (U V : Submodule ℝ E) : U →ₗ[ℝ] V :=
  V.orthogonalProjectionOnto.toLinearMap.comp U.subtype

def cosines (U V : Submodule ℝ E) (m : ℕ) (i : Fin m) :=
  (compareSpaces U V).singularValues i

theorem principal_frames (U V : Submodule ℝ E)
    (hu : finrank ℝ U = m) (hv : finrank ℝ V = m) :
    ∃ u v : Fin m → E, Submodule.span ℝ (Set.range u) = U ∧
      Submodule.span ℝ (Set.range v) = V ∧ Principal u v (cosines U V m) := by
  have dim : m = min (finrank ℝ U) (finrank ℝ V) := by simp [hu,hv]
  obtain ⟨a,b,ha,hb,ev,_⟩ := singular_system (compareSpaces U V) dim
  let u (i : Fin m) : E := a i
  let v (i : Fin m) : E := b i
  have cu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp ha
  have cv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp hb
  refine ⟨u,v,?_,?_,cu,cv,fun i => (compareSpaces U V).singularValues_nonneg i,?_⟩
  · apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i => (a i).property)
    · rw [finrank_span_eq_card cu.linearIndependent,Fintype.card_fin,hu]
  · apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i => (b i).property)
    · rw [finrank_span_eq_card cv.linearIndependent,Fintype.card_fin,hv]
  · intro i j
    have h : ⟪compareSpaces U V (a i),b j⟫_ℝ = ⟪u i,v j⟫_ℝ :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (b j) (u i)
    rw [← h,ev,real_inner_smul_left,orthonormal_iff_ite.mp hb]
    simp [cosines]

theorem two_target_frontiers (U V : Submodule ℝ E)
    (hu : finrank ℝ U = m) (hv : finrank ℝ V = m) :
    ∃ u v : Fin m → E, Submodule.span ℝ (Set.range u) = U ∧
      Submodule.span ℝ (Set.range v) = V ∧ Principal u v (cosines U V m) ∧
      (∀ r, RotFeasible u v r ↔ radius (cosines U V m) ≤ r) ∧
      (∀ r, (∃ f, Orthonormal ℝ f ∧ planeError f u ≤ r ∧ planeError f v ≤ r) ↔
        planeRadius (cosines U V m) ≤ r) := by
  obtain ⟨u,v,l,r,z⟩ := principal_frames U V hu hv
  exact ⟨u,v,l,r,z,rotation_radius_iff z,plane_radius_iff z⟩

end
end Relations
