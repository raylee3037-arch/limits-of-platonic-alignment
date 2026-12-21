import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Basic.Real.Basic

/-! The two full training operators in the strengthened example.
Rows of D are edge constraints, and the second sector uses their
dual Gram matrix from the other model. Arbitrary scaling and shift. -/
namespace Relations
noncomputable section
open Matrix Polynomial
open scoped Matrix
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

def companion (A B : Matrix m n ℝ) (c : ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks (Aᵀ*(c • A)) 0 0 ((c • B)*Bᵀ)

theorem twin_characteristic (A B : Matrix m n ℝ) (c : ℝ)
    (h : Fintype.card m ≤ Fintype.card n) :
    (companion A B c).charpoly=(companion B A c).charpoly := by
  unfold companion
  rw [charpoly_fromBlocks_zero₁₂,charpoly_fromBlocks_zero₁₂,
      charpoly_mul_comm_of_le _ _ h,charpoly_mul_comm_of_le Bᵀ _ h]
  rw [mul_assoc,mul_assoc,mul_comm ((c • A)*Aᵀ).charpoly]

theorem training_spectrum (A B : Matrix m n ℝ) (g l : ℝ)
    (h : Fintype.card m ≤ Fintype.card n) :
    (companion A B (-g) - scalar _ (-l)).charpoly=
      (companion B A (-g) - scalar _ (-l)).charpoly := by
  rw [charpoly_sub_scalar,charpoly_sub_scalar,twin_characteristic A B _ h]

end
end Relations
