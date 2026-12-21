import Midpoint
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Matrices act on output columns from the left, so the transported
line constraint is A_c u_e = A_d u_e. -/
namespace Relations
noncomputable section
open Finset Align Approx Matrix
open scoped InnerProductSpace Matrix
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

abbrev Ax (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
abbrev Frame (E : Type) (m : ℕ) := Fin m → E
def Orth (A : Ax m) := A * Aᵀ = 1

def act (A : Ax m) (u : Frame E m) (j : Fin m) := ∑ k, A j k • u k
def coord (u f : Frame E m) : Ax m := Matrix.of fun j k => ⟪u k,f j⟫_ℝ

variable {A B : Ax m} {u v f : Frame E m}
theorem orth_rows : Orth A ↔ ∀ i j, ∑ k, A i k * A j k = if i=j then 1 else 0 := by
  constructor
  · intro h i j
    have := congrArg (fun R : Ax m => R i j) (show A*Aᵀ=1 from h)
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using this
  · intro h
    apply Matrix.ext
    intro i j
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using h i j

theorem orth_transpose (h : Orth A) : Orth Aᵀ := by
  rw [Orth,Matrix.transpose_transpose]
  exact mul_eq_one_comm.mp (show A*Aᵀ=1 from h)

theorem orth_mul (h : Orth A) (k : Orth B) : Orth (A*B) := by
  unfold Orth at *
  rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc B,k,Matrix.one_mul,h]

theorem act_one (u : Frame E m) : act 1 u=u := by
  funext i
  simp [act,Matrix.one_apply,ite_smul]

theorem act_mul (A B : Ax m) (u : Frame E m) : act A (act B u)=act (A*B) u := by
  funext i
  simp only [act,Finset.smul_sum,smul_smul,Matrix.mul_apply,Finset.sum_smul]
  rw [sum_comm]

theorem act_gram (h : Orthonormal ℝ u) (A B : Ax m) (i j : Fin m) :
    ⟪act A u i,act B u j⟫_ℝ=∑ k, A i k*B j k := by
  simp [act,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    orthonormal_iff_ite.mp h,mul_comm]

theorem act_white (h : Orthonormal ℝ u) :
    Orthonormal ℝ (act A u) ↔ Orth A := by
  rw [orthonormal_iff_ite,orth_rows]
  simp only [act_gram h]

theorem coord_act (h : Orthonormal ℝ u) (A : Ax m) : coord u (act A u)=A := by
  ext i j
  simp [coord,act,inner_sum,real_inner_smul_right,orthonormal_iff_ite.mp h]

theorem coord_cross (h : ∀ i j, ⟪v i,u j⟫_ℝ=0) (A : Ax m) :
    coord v (act A u)=0 := by
  ext i j
  simp [coord,act,inner_sum,real_inner_smul_right,h]

theorem act_unique (h : Orthonormal ℝ u) (e : act A u=act B u) : A=B := by
  simpa only [coord_act h] using congrArg (coord u) e

def rowPower (A : Ax m) (j : Fin m) := ∑ k, (A j k)^2

theorem row_orth (h : Orth A) (j : Fin m) : rowPower A j=1 := by
  simpa only [rowPower,pow_two,↓reduceIte] using orth_rows.mp h j j

theorem coord_cap (h : Orthonormal ℝ u) (g : Orthonormal ℝ f) (j : Fin m) :
    rowPower (coord u f) j ≤ 1 := by
  simpa only [rowPower,coord,Matrix.of_apply,g.norm_eq_one,one_pow] using bessel h (f j)

theorem remainder_sq (h : Orthonormal ℝ u) (g : Orthonormal ℝ f) (j : Fin m) :
    ‖act (coord u f) u j - f j‖^2 = 1-rowPower (coord u f) j := by
  have e : ⟪act (coord u f) u j, f j⟫_ℝ=rowPower (coord u f) j := by
    simp only [act,sum_inner,real_inner_smul_left,coord,Matrix.of_apply,rowPower,pow_two]
  rw [norm_sub_sq_real,← real_inner_self_eq_norm_sq,act_gram h,e,g.norm_eq_one]
  simp only [rowPower,pow_two]
  ring

theorem full_rows (h : Orthonormal ℝ u) (g : Orthonormal ℝ f)
    (e : ∀ j, rowPower (coord u f) j=1) :
    f=act (coord u f) u ∧ Orth (coord u f) := by
  have eq : f=act (coord u f) u := by
    funext j
    have z := remainder_sq h g j
    rw [e j,sub_self] at z
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp z))).symm
  exact ⟨eq,(act_white h).mp (eq ▸ g : Orthonormal ℝ (act (coord u f) u))⟩

end
end Relations
