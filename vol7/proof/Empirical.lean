import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Use of a three-site positive form after each of the three
functions is white. Positive definiteness of the particular data
matrix is checked separately on integers by checks/triad.py. -/
namespace Suspension
noncomputable section

theorem correlation_dual {a b c u v w p q r h : ℝ}
    (x : 0≤u) (y : 0≤v) (z : 0≤w) (mass : u+v+w = 1)
    (pd : 0 < 2*p+2*q+2*r-2*u*a-2*v*b-2*w*c)
    (lo : h≤a) (mid : h≤b) (hi : h≤c) : h < p+q+r := by
  have k := add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo x)
    (mul_le_mul_of_nonneg_left mid y)) (mul_le_mul_of_nonneg_left hi z)
  rw [← add_mul,← add_mul,mass,one_mul] at k
  linarith

theorem strict_preclusion {a b c u v w p q r h : ℝ}
    (x : 0≤u) (y : 0≤v) (z : 0≤w) (mass : u+v+w = 1)
    (pd : 0 < 2*p+2*q+2*r-2*u*a-2*v*b-2*w*c)
    (goal : p+q+r≤h) : a<h ∨ b<h ∨ c<h := by
  by_contra! g
  exact (not_le.mpr (correlation_dual x y z mass pd g.1 g.2.1 g.2.2)) goal

theorem integer_edge {x a b h : ℝ} (w : 0<x)
    (witness : h^2*a*b ≤ x^2) (t : ℝ) (norm : t^2=a*b) (pos : 0<t) :
    h≤x/t := by
  rw [le_div_iff₀ pos]
  have k : (h*t)^2≤x^2 := by rw [mul_pow,norm];linarith
  nlinarith

theorem held_separation :
    1140276/(10000000:ℝ) < 117/1000 ∧
    117/(1000:ℝ) < 1206237/10000000 ∧
    2-2*(1206237/(10000000:ℝ)) < 1766/1000 ∧
    1766/(1000:ℝ) < 2-2*(1140276/10000000) := by norm_num

end
end Suspension
