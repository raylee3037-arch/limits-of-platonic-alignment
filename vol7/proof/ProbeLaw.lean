import Actuator
import Feedback

/-! Closing the loop on one active probe leaf. Start with the stochastic
matrix on keys and obtain the real population loss. No nonnegativity or
spectral premises have to be supplied by the user. -/
namespace Suspension
noncomputable section
open Finset Align Approx Platonic
open scoped Classical InnerProductSpace

theorem axis_band (x : Digit) : |√2*phaseSix x 0|≤2 := by
  have h : √2*phaseSix x 0=axisX x := by
    simp only [phase_xy,ite_true]
    linear_combination (axisX x/2)*Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  rw [h]
  fin_cases x <;> norm_num [axisX]

theorem mixed_positive (i j : Digit) {d t : ℝ} (hd : |d|≤1) (ht : |t|≤1) :
    0 < (1+1/8*⟪phaseSix i,phaseSix j⟫_ℝ) +
       (1/32*d*t + √2/48*(phaseSix i 0*t+d*phaseSix j 0)) := by
  have e : |d*t|≤1 := by rw [abs_mul]; simpa using mul_le_mul hd ht (abs_nonneg _) zero_le_one
  have f (w : Digit) (x : ℝ) (hx : |x|≤1) : |√2*phaseSix w 0*x|≤2 := by
    rw [abs_mul]
    simpa using mul_le_mul (axis_band w) hx (abs_nonneg _) (by norm_num)
  linarith [(abs_le.mp e).1,(abs_le.mp (f i t ht)).1,(abs_le.mp (f j d hd)).1,six_legal i j]

variable {I X R : Type} [Fintype I] [Fintype X] [Fintype R] [Nonempty I] [Nonempty X]
variable {w : I ⊕ X → R → ℝ} {b : ℕ}

def LeafAligned (w : I ⊕ X → R → ℝ) :=
  GoodFeedback (obsMass w) (obsShift w) (1/8) (1/32) (√2/48)

theorem actuator_exact (v : ValidLeaf w b) :
    LeafAligned w ↔ NeutralLeaf w := by
  unfold LeafAligned
  rw [← no_shift_iff v]
  refine feedback_iff obs_pos (sum_obs v) (obs_center v) (by norm_num) (by positivity)
    (by norm_num) ?_
  intro x y
  simp only [recordPairs,coupledPairs,phasePairs,Function.comp_apply,← mul_add]
  have hx := mul_pos (sixth_pos x.1) (obs_pos x.2)
  have hy := mul_pos (sixth_pos y.1) (obs_pos y.2)
  exact (mul_pos (mul_pos hx hy)
    (mixed_positive x.1 y.1 (obs_bound v x.2) (obs_bound v y.2))).le

theorem actuator_budget :
    (∃ w : I ⊕ X → R → ℝ, ValidLeaf w b ∧ LeafAligned w) ↔
      Fintype.card X ≤ Fintype.card R * (b-Fintype.card I) := by
  rw [← leaf_iff]
  exact exists_congr (fun _ => and_congr_right (fun v => actuator_exact v))

theorem actuator_randomness (v : ValidLeaf w b) (good : LeafAligned w)
    (small : b<Fintype.card I+Fintype.card X) :
    ∃ x r s, 0<w x r ∧ 0<w x s ∧ r≠s := by
  by_contra! bad
  exact small.not_ge (leaf_needs_draws v ((actuator_exact v).mp good) bad)
end
end Suspension
