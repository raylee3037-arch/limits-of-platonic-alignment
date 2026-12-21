import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The profiled linear predictor has a separate calculation. The core
estimate uses rational arithmetic (all decimals below are exact). -/
namespace Suspension
noncomputable section

theorem absorb_quadratic (e p : ℝ) :
    0.40*e^2 ≤ 1.94*(0.370*e^2+p^2)-0.506*(0.65*e+0.05*p)^2-
      0.056*e^2-(0.016*e^2+0.303*e*p+0.730*p^2) := by
  linarith [sq_nonneg e,sq_nonneg p,sq_nonneg (e-6*p)]

theorem shifted_absorption {e p m n t δ a w g : ℝ}
    (gap : n=m-t*a-δ)
    (slope : w=2*m*t)
    (s : 1.94≤m+n-t*a)
    (lower : 0.370*e^2+p^2≤δ)
    (dx : a^2≤(0.65*e+0.05*p)^2)
    (small : t^2+1/4≤0.506)
    (cost : g≤0.056*e^2+(0.016*e^2+0.303*e*p+0.730*p^2)) :
    w*a+a^2/4+0.40*e^2≤m^2-n^2-g := by
  have nn : 0≤δ := le_trans (by nlinarith [sq_nonneg e,sq_nonneg p]) lower
  have h : m^2-n^2=w*a+(m+n-t*a)*δ-t^2*a^2 := by rw [gap,slope];ring
  rw [h]
  linear_combination (a^2)*small + 0.506*dx + δ*s + 1.94*lower + cost +
    absorb_quadratic e p

theorem linear_budget {w x j ν e : ℝ}
    (drop : w*(x+2*(j-ν))+2*(1-ν-w)*(j-ν)+0.40*e^2+x^2/4-(j-ν)^2≤0)
    (q : 0<w) (s : w≤1-ν) (either : ν=0 ∨ w=1-ν)
    (v : 0≤ν) (t : ν≤0.008) (a : 0≤j) (b : j≤0.008)
    (lo : -(1/12)≤x) (hi : x≤1/12) :
    x+2*(j-ν)≤ -0.38*e^2 := by
  have pos : 0≤2*(1-ν-w)*(j-ν) := by
    rcases either with z|z
    · rw [z] at s ⊢
      exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr s)) (by linarith)
    rw [z,sub_self,mul_zero,zero_mul]
  by_cases h : w≤0.99
  · have z : ν=0 := by rcases either with g|g; exact g;linarith
    rw [z] at drop ⊢
    have u : j^2≤2*(1-0-w)*(j-0) := by nlinarith
    apply le_of_mul_le_mul_left _ q
    nlinarith [sq_nonneg x,mul_le_mul_of_nonneg_right h (sq_nonneg e)]
  let c := w-(j-ν)/2+x/4
  have r : 0<c := by unfold c;linarith
  have k : c≤1.03 := by unfold c;linarith
  have p : c*(x+2*(j-ν))+0.40*e^2≤0 := by
    unfold c
    linear_combination drop + pos
  apply le_of_mul_le_mul_left _ r
  nlinarith [mul_le_mul_of_nonneg_right k (sq_nonneg e)]

theorem linear_pair {x y j k e f v u z a d : ℝ}
    (first : x+2*j≤d-0.38*e) (second : y+2*k≤d-0.38*f)
    (root : a≤0.111*(2*(e+f+v+u)+z)) (nn : 0≤e+f) (nv : 0≤v+u)
    (nz : 0≤z) :
    (x+2*j+y+2*k+a-z-v-u)/2≤d := by linarith
end
end Suspension
