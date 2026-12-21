import Harmonic
import Design
import Mathlib.Tactic.FinCases

/-! The six-state payload. The coordinates are exact radicals. -/
namespace Suspension
noncomputable section
open Finset Align Approx
open scoped InnerProductSpace

def sixth (_ : Digit) : ℝ := 1/6

def axisX (j : Digit) : ℝ :=
  match j with
  | 0 => 2
  | 1 => 1
  | 2 => -1
  | 3 => -2
  | 4 => -1
  | 5 => 1

def axisY (j : Digit) : ℝ :=
  match j with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 0
  | 4 => -1
  | 5 => -1

def phaseSix (j : Digit) : Vec 2 :=
  WithLp.toLp 2 fun i => if i=0 then axisX j * √2/2 else axisY j * √6/2

theorem sixth_total : ∑ j, sixth j=1 := by norm_num [sixth]

theorem sixth_pos (j : Digit) : 0<sixth j := by norm_num [sixth]

theorem phase_xy (i : Fin 2) (j : Digit) :
    phaseSix j i=if i=0 then axisX j * √2/2 else axisY j * √6/2 := rfl

set_option maxHeartbeats 1100000 in
theorem six_white : White sixth phaseSix := by
  have a := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have b := Real.sq_sqrt (by norm_num : (0:ℝ)≤6)
  constructor
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_succ,sixth,phase_xy,axisX,axisY] <;> ring
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ,sixth,phase_xy,axisX,axisY] <;> linarith

theorem phase_moment (i j : Digit) :
    ⟪phaseSix i,phaseSix j⟫_ℝ=(axisX i*axisX j+3*(axisY i*axisY j))/2 := by
  have a := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have b := Real.sq_sqrt (by norm_num : (0:ℝ)≤6)
  rw [inner_coords]
  norm_num [Fin.sum_univ_succ,phase_xy]
  linear_combination (axisX i*axisX j/4)*a + (axisY i*axisY j/4)*b

theorem phase_length (i : Digit) : ⟪phaseSix i,phaseSix i⟫_ℝ=2 := by
  rw [phase_moment]
  fin_cases i <;> norm_num [axisX,axisY]

theorem six_legal (i j : Digit) : 0 < 1+3/8*⟪phaseSix i,phaseSix j⟫_ℝ := by
  have t : 0≤⟪phaseSix i+phaseSix j,phaseSix i+phaseSix j⟫_ℝ := real_inner_self_nonneg
  rw [inner_add_left,inner_add_right,inner_add_right,phase_length,phase_length,
    real_inner_comm (phaseSix i)] at t
  linarith

theorem six_law : PositivePairs sixth (phasePairs sixth phaseSix (3/8)) :=
  phase_valid sixth_pos sixth_total six_white (fun i j => (six_legal i j).le)

end
end Suspension
