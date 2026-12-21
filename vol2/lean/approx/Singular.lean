import Rigid
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A real thin singular system, with the zero slots retained.
The Gram isometry from the previous note fills the kernel directions. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def ky (T : E →ₗ[ℝ] F) (m : ℕ) : ℝ := ∑ i : Fin m, T.singularValues i

theorem out_of_cast {m n : ℕ} (h : m ≤ n) (i : Fin n)
    (hi : i ∉ Set.range (Fin.castLEEmb h)) : m ≤ i.val := by
  by_contra! e
  exact hi ⟨⟨i.val,e⟩,rfl⟩

theorem singular_system (T : E →ₗ[ℝ] F) {r : ℕ}
    (hr : r = min (finrank ℝ E) (finrank ℝ F)) :
    ∃ (a : Fin r → E) (b : Fin r → F),
      Orthonormal ℝ a ∧ Orthonormal ℝ b ∧
      (∀ i, T (a i) = T.singularValues i • b i) ∧
      ∀ x y, ⟪T x, y⟫_ℝ = ∑ i : Fin r, T.singularValues i * (⟪a i,x⟫_ℝ * ⟪b i,y⟫_ℝ) := by
  let e := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  have gram (i j : Fin (finrank ℝ E)) :
      ⟪T (e i), T (e j)⟫_ℝ = (T.singularValues i)^2 * (if i = j then 1 else 0) := by
    rw [← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply,
      T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl, real_inner_smul_left,
      T.sq_singularValues_fin rfl, orthonormal_iff_ite.mp e.orthonormal]
    rfl
  have he : r ≤ finrank ℝ E := hr ▸ min_le_left _ _
  have hf : r ≤ finrank ℝ F := hr ▸ min_le_right _ _
  let u := Fin.castLEEmb he
  let v := Fin.castLEEmb hf
  let a := e ∘ u
  let c := stdOrthonormalBasis ℝ F ∘ v
  have ha : Orthonormal ℝ a := e.orthonormal.comp u u.injective
  have hc : Orthonormal ℝ c := (stdOrthonormalBasis ℝ F).orthonormal.comp v v.injective
  have hg (i j : Fin r) :
      ⟪T (a i),T (a j)⟫_ℝ = ⟪T.singularValues i • c i,T.singularValues j • c j⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp hc]
    change ⟪T (e (u i)),T (e (u j))⟫_ℝ = _
    rw [gram]
    by_cases hij : i = j
    · subst j
      simp only [ite_true, mul_one, sq]
      rfl
    · simp [hij]
  obtain ⟨Q,hQ⟩ := (rotation_iff_gram _ _).mpr hg
  let b := Q ∘ c
  have hb : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [b, Function.comp_apply, Q.inner_map_map, orthonormal_iff_ite.mp hc]
  have map_a (i : Fin r) : T (a i) = T.singularValues i • b i := by
    rw [hQ,map_smul]
    rfl
  refine ⟨a,b,ha,hb,map_a,fun x y => ?_⟩
  have zero_tail (i : Fin (finrank ℝ E)) (hi : i ∉ Set.range u) : T (e i) = 0 := by
    have hle : finrank ℝ T.range ≤ r := by
      rw [hr]
      exact le_min T.finrank_range_le T.range.finrank_le
    have hz := (T.singularValues_eq_zero_iff_le_finrank_range).mpr
      (hle.trans (out_of_cast he i hi))
    rw [← norm_eq_zero]
    have h0 := gram i i
    rw [hz,real_inner_self_eq_norm_sq] at h0
    simpa using h0
  calc
    _ = ∑ i, ⟪e i,x⟫_ℝ * ⟪T (e i),y⟫_ℝ := by
      conv_lhs => rw [← e.sum_repr x]
      simp only [map_sum,map_smul,sum_inner,real_inner_smul_left,OrthonormalBasis.repr_apply_apply]
    _ = _ := by
      symm
      refine Fintype.sum_of_injective u u.injective _ _ (fun i hi => ?_) (fun i => ?_)
      · simp [zero_tail i hi]
      · change _ = ⟪a i,x⟫_ℝ * ⟪T (a i),y⟫_ℝ
        rw [map_a,real_inner_smul_left]
        ring

end
end Approx
