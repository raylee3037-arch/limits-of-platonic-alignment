import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.Real.Basic

/-! Quantitative part of the several-task theorem. Variables x,y,r are
p times leakage, p times the rms coefficient disagreement, and the rms
off-class component. All scores in the common squared scale. -/
namespace Relations
noncomputable section
variable {p x y r η v t d : ℝ}

def transferBound (p x y r : ℝ) :=
  (1-p)^2 - ((1-p)^2-16*p^2)*r^2-32*(1-p)*y^2 +
  (x+3*y)^2+
  2*(1+3*p)*(x+3*y)*r

def envelope (p x y r : ℝ) :=
  (1-p)^2+3/2*x^2+16/5*x*r-1/3*r^2-y^2

theorem complete_square (p x y r : ℝ) :
    (1-p)^2-9/10*r^2-22*y^2+x^2+6*x*y+11/5*x*r+33/5*y*r ≤ envelope p x y r := by
  unfold envelope
  have pos : 0 ≤ (42*y-6*x-33/5*r)^2/84 := by positivity
  have prod : 0 ≤ (x+r)^2 := sq_nonneg _
  nlinarith [sq_nonneg x,sq_nonneg r]

theorem use_envelope (hp : 0≤p) (small : p≤1/32) (hx : 0≤x) (hy : 0≤y) (hr : 0≤r)
    (he : v ≤ transferBound p x y r) : v ≤ envelope p x y r := by
  apply he.trans
  apply le_trans _ (complete_square p x y r)
  have u : 9/10 ≤ (1-p)^2-16*p^2 := by nlinarith
  have a : 31 ≤ 32*(1-p) := by linarith
  have b : 2*(1+3*p) ≤ 11/5 := by linarith
  unfold transferBound
  linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg r),
    mul_le_mul_of_nonneg_right a (sq_nonneg y),
    mul_le_mul_of_nonneg_right b (show 0≤(x+3*y)*r by positivity)]

theorem tilted_gain (hp : 0≤p) (small : p≤1/32)
    (hd : 0≤d) (hd' : d^2=1+p^2)
    (g : 1-p+(2/d-(1-p)-2*p)*x^2 ≤ t) :
    (1-p)^2+9/5*x^2 ≤ t^2 := by
  have hpos : 0 < d := by nlinarith
  have t1 : (999:ℝ)/500 ≤ 2/d := by
    rw [le_div_iff₀ hpos]
    nlinarith [show d≤(1001:ℝ)/1000 by nlinarith]
  have t2 : (24:ℝ)/25 ≤ 2/d-(1-p)-2*p := by linarith
  have t3 : 1-p+24/25*x^2 ≤ t := by
    linarith [mul_le_mul_of_nonneg_right t2 (sq_nonneg x)]
  have t4 : 0 ≤ 1-p+24/25*x^2 := by nlinarith
  have t5 := pow_le_pow_left₀ t4 t3 2
  linarith [mul_le_mul_of_nonneg_right small (sq_nonneg x),sq_nonneg (x^2),sq_nonneg x]

theorem off_class_lower (hx : 0<x) (he : v ≤ envelope p x y r)
    (better : (1-p)^2+9/5*x^2 ≤ v+η) :
    3/32*x-5*η/(16*x) ≤ r := by
  rw [sub_le_comm,le_div_iff₀ (by positivity : 0<16*x)]
  unfold envelope at he
  linarith [sq_nonneg y,sq_nonneg r]

theorem off_class_upper (he : v ≤ envelope p x y r)
    (near : (1-p)^2 ≤ v+η) :
    r^2/6+y^2 ≤ 17*x^2+η := by
  unfold envelope at he
  linarith [sq_nonneg (r-48/5*x),sq_nonneg x]

theorem zero_isolated (he : v ≤ envelope p 0 y r)
    (near : (1-p)^2 ≤ v) : r=0 ∧ y=0 := by
  unfold envelope at he
  constructor <;> nlinarith [sq_nonneg r,sq_nonneg y]

end
end Relations
