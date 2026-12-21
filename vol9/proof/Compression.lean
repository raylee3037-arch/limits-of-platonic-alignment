import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Abel

/-! Whitening is equivalent to completing the minimum lift with an
orthogonal nullspace factor. Coordinates here are centered isometries. -/
namespace Recall
open Matrix
variable {A M I : Type} [Fintype A] [Fintype M] [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem lift_cross (L : Matrix A M ℝ) (D : Matrix A I ℝ) (W : Matrix M I ℝ)
    (hw : L * W = 0) : (Lᵀ * D)ᵀ * W = 0 := by
  rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,hw,Matrix.mul_zero]

omit [Fintype I] [DecidableEq I] in
theorem lift_gram (L : Matrix A M ℝ) (D : Matrix A I ℝ) (W : Matrix M I ℝ)
    (hw : L * W = 0) :
    (Lᵀ*D+W)ᵀ*(Lᵀ*D+W) = Dᵀ*(L*Lᵀ)*D + Wᵀ*W := by
  have z : Wᵀ*(Lᵀ*D)=0 := by
    have h := congrArg Matrix.transpose (lift_cross L D W hw)
    simpa only [transpose_mul,transpose_transpose,transpose_zero] using h
  rw [transpose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,lift_cross L D W hw,z,zero_add,add_zero,
    transpose_mul,transpose_transpose]
  simp only [Matrix.mul_assoc]

omit [Fintype I] in
theorem white_lift_iff (L : Matrix A M ℝ) (X D : Matrix A I ℝ)
    (range_eq : (L*Lᵀ)*D = X) :
    (∃ F : Matrix M I ℝ, L*F = X ∧ Fᵀ*F=1) ↔
    ∃ W : Matrix M I ℝ, L*W=0 ∧ Wᵀ*W=1-Dᵀ*X := by
  constructor
  · rintro ⟨F,read,white⟩
    let W := F-Lᵀ*D
    have z : L*W=0 := by rw [show W=F-Lᵀ*D from rfl,Matrix.mul_sub,read,← Matrix.mul_assoc,range_eq,sub_self]
    refine ⟨W,z,?_⟩
    have e := lift_gram L D W z
    rw [show Lᵀ*D+W=F by unfold W; abel,white,Matrix.mul_assoc,range_eq] at e
    exact eq_sub_of_add_eq (by rw [add_comm]; exact e.symm)
  · rintro ⟨W,z,gram⟩
    refine ⟨Lᵀ*D+W,?_,?_⟩
    · rw [Matrix.mul_add,← Matrix.mul_assoc,range_eq,z,add_zero]
    · rw [lift_gram L D W z,gram,Matrix.mul_assoc,range_eq]
      abel

omit [Fintype A] [DecidableEq I] in
theorem white_rank (X : Matrix A I ℝ) (L : Matrix A M ℝ) (F : Matrix M I ℝ)
    (h : L*F=X) : X.rank ≤ Fintype.card M := by
  rw [← h]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

end Recall
