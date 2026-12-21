import Anchor

/-! Ky Fan energy in a subspace. A full set of input axes captures exactly
the sum of squared singular values, irrespective of the output dimension. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {m : ℕ}

def powerSum (T : E →ₗ[ℝ] F) (m : ℕ) : ℝ :=
  ∑ i : Fin m, T.singularValues i ^ 2

def eig (T : E →ₗ[ℝ] F) := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl

theorem energy_expansion (T : E →ₗ[ℝ] F) (x : E) :
    ‖T x‖^2 = ∑ i : Fin (finrank ℝ E), T.singularValues i ^ 2 * ⟪eig T i,x⟫_ℝ^2 := by
  rw [← real_inner_self_eq_norm_sq,← LinearMap.adjoint_inner_left,← LinearMap.comp_apply]
  conv_lhs => lhs; rw [← (eig T).sum_repr' x]
  simp only [map_sum,map_smul,sum_inner,real_inner_smul_left]
  apply sum_congr rfl
  intro i _
  rw [eig,T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl,
    real_inner_smul_left,T.sq_singularValues_fin rfl]
  change _ * (T.isSymmetric_adjoint_comp_self.eigenvalues rfl i * _) = _
  ring

theorem eig_norm (T : E →ₗ[ℝ] F) (i : Fin (finrank ℝ E)) :
    ‖T (eig T i)‖^2 = T.singularValues i ^ 2 := by
  rw [energy_expansion]
  simp [orthonormal_iff_ite.mp (eig T).orthonormal]

theorem power_upper (T : E →ₗ[ℝ] F) {u : Fin m → E} (hu : Orthonormal ℝ u) :
    ∑ j, ‖T (u j)‖^2 ≤ powerSum T m := by
  have hm : m ≤ finrank ℝ E := by simpa using hu.linearIndependent.fintype_card_le_finrank
  have hn (i j : ℕ) (hij : i ≤ j) : (T.singularValues j)^2 ≤ (T.singularValues i)^2 :=
    pow_le_pow_left₀ (T.singularValues_nonneg j) (T.singularValues_antitone hij) 2
  have he := (eig T).orthonormal
  simp only [energy_expansion]
  rw [sum_comm]
  simp only [← mul_sum]
  exact fill_first (fun i => (T.singularValues i)^2) (fun _ => sq_nonneg _)
    (fun _ _ hij => hn _ _ hij) hm _ (local_cap he hu)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _) (budget_inner he hu)

theorem power_attain (T : E →ₗ[ℝ] F) (hm : m ≤ finrank ℝ E) :
    ∃ u : Fin m → E, Orthonormal ℝ u ∧ ∑ j, ‖T (u j)‖^2 = powerSum T m := by
  let e := Fin.castLEEmb hm
  exact ⟨eig T ∘ e,(eig T).orthonormal.comp e e.injective,
    sum_congr rfl fun j _ => eig_norm T (e j)⟩

theorem full_power {n : ℕ} (T : E →ₗ[ℝ] F) (e : OrthonormalBasis (Fin n) ℝ E)
    (h : finrank ℝ E = n) : ∑ j, ‖T (e j)‖^2 = powerSum T n := by
  subst n
  rw [powerSum]
  simp only [energy_expansion]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  have he := e.sum_inner_mul_inner (eig T i) (eig T i)
  rw [real_inner_self_eq_norm_sq,(eig T).orthonormal.norm_eq_one,one_pow] at he
  conv_rhs => rw [← mul_one ((T.singularValues i)^2),← he]
  congr 1
  exact sum_congr rfl fun j _ => by rw [sq,real_inner_comm (eig T i)]

theorem power_le_ky (T : E →ₗ[ℝ] F) (hc : ∀ x, ‖T x‖ ≤ ‖x‖) (m : ℕ) :
    powerSum T m ≤ ky T m := by
  apply sum_le_sum
  intro i _
  have h : T.singularValues i ≤ 1 := by
    by_cases hi : i.val < finrank ℝ E
    · let j : Fin (finrank ℝ E) := ⟨i.val,hi⟩
      have h₁ := hc (eig T j)
      rw [(eig T).orthonormal.norm_eq_one] at h₁
      have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
      rw [eig_norm,one_pow] at h₂
      change T.singularValues j ≤ 1
      nlinarith only [h₂]
    exact (T.singularValues_of_finrank_le (not_lt.mp hi)).le.trans zero_le_one
  nlinarith only [mul_nonneg (T.singularValues_nonneg i) (sub_nonneg.mpr h)]

end
end Approx
