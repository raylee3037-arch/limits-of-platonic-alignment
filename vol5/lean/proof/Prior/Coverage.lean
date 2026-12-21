import SpectralWindow

/-! A view can fit all projected columns into an m-frame, even when some
projections vanish. This controls how much of a prescribed subspace is visible. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {m : ℕ}

def overlap (h u : Fin m → E) : ℝ := ∑ i, ∑ j, ⟪h i,u j⟫_ℝ^2

def visible (U : Submodule ℝ E) (h : Fin m → E) : ℝ :=
  ∑ i, ‖U.orthogonalProjectionOnto (h i)‖^2

theorem coverage_upper (U : Submodule ℝ E) (h : Fin m → E) {u : Fin m → U}
    (hu : Orthonormal ℝ u) : overlap h (fun i => (u i).val) ≤ visible U h := by
  apply sum_le_sum
  intro i _
  refine le_trans ?_ (bessel hu (U.orthogonalProjectionOnto (h i)))
  exact sum_le_sum fun j _ => by
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,real_inner_comm (h i)]

omit [FiniteDimensional ℝ E] in
theorem square_coefficients {v : Fin m → E} (hv : Orthonormal ℝ v) (c : Fin m → ℝ) :
    ∑ j, ⟪∑ i, c i • v i,v j⟫_ℝ^2 = ‖∑ i, c i • v i‖^2 := by
  rw [← real_inner_self_eq_norm_sq,hv.inner_sum]
  simp only [hv.inner_left_fintype,starRingEnd_apply,star_trivial,sq]

theorem image_frame (T : Vec m →ₗ[ℝ] E) (hd : m ≤ finrank ℝ E) :
    ∃ v : Fin m → E, Orthonormal ℝ v ∧ ∀ x, ∑ j, ⟪T x,v j⟫_ℝ^2 = ‖T x‖^2 := by
  obtain ⟨u,v,hu,hv,he,_⟩ := ky_attain T (by simp [Vec]) hd
  have hg (i j : Fin m) : ⟪u i,u j⟫_ℝ = ⟪axes m i,axes m j⟫_ℝ := by
    rw [orthonormal_iff_ite.mp hu,orthonormal_iff_ite.mp (axes m).orthonormal]
  obtain ⟨Q,hQ⟩ := (rotation_iff_gram _ _).mpr hg
  refine ⟨v,hv,fun x => ?_⟩
  have hx : ∑ j, ⟪u j,x⟫_ℝ • u j = x := by
    simp only [hQ]
    exact ((axes m).map Q).sum_repr' x
  have e : T x = ∑ j, (⟪u j,x⟫_ℝ * T.singularValues j) • v j := by
    conv_lhs => rw [← hx]
    simp only [map_sum,map_smul,he,smul_smul]
  rw [e]
  exact square_coefficients hv _

theorem coverage_attain (U : Submodule ℝ E) (h : Fin m → E) (hd : m ≤ finrank ℝ U) :
    ∃ u : Fin m → U, Orthonormal ℝ u ∧ overlap h (fun i => (u i).val) = visible U h := by
  let T := synth (fun i => U.orthogonalProjectionOnto (h i))
  obtain ⟨v,hv,e⟩ := image_frame T hd
  refine ⟨v,hv,?_⟩
  apply sum_congr rfl
  intro i _
  have he := e (axes m i)
  unfold T at he
  simp only [on_axis,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] at he
  exact he

omit [FiniteDimensional ℝ E] in
theorem overlap_at_most {h u : Fin m → E} (hh : Orthonormal ℝ h) (hu : Orthonormal ℝ u) :
    overlap h u ≤ m := budget_inner hh hu

theorem visible_at_most (U : Submodule ℝ E) {h : Fin m → E} (hh : Orthonormal ℝ h) :
    visible U h ≤ m := by
  calc
    _ ≤ ∑ i, ‖h i‖^2 := sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (U.norm_orthogonalProjectionOnto_apply_le _) 2
    _ = _ := by simp [hh.norm_eq_one]

end
end Approx
