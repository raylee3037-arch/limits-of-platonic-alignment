import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Algebraic parts of the spectral barrier and finite accuracy result.
The analytic argument supplies covariance bounds and the vector norm
inequalities. Here ℓ denotes the lower bound for the second moment,
r = 3 q H, t = 3 q I, u = ‖(2U-1)ᵀ e‖ and z = ‖G e‖.
-/
namespace Stable

theorem projected_square (x y a b : ℝ) :
    4*((a-x)^2+b^2) =
    x^2+y^2+(2*a-x)^2+(2*b-y)^2-2*((2*a-x)*x-(2*b-y)*y) := by ring

theorem gap_floor {ℓ r t u z : ℝ} (tp : 0 ≤ t) (tr : t ≤ r) (rl : r ≤ ℓ)
    (projected : (ℓ-t)*(1+u^2)-2*u*z ≤ 4*(r-t)) :
    ℓ*(ℓ-4*r) ≤ z^2 := by
  have a := mul_le_mul_of_nonneg_left projected (sub_nonneg.mpr (tr.trans rl))
  have b := mul_nonneg tp (show 0 ≤ 2*ℓ+4*r-3*t by linarith)
  linarith only [a,b,sq_nonneg ((ℓ-t)*u-z)]

theorem barrier_gaps {r t u z : ℝ} (tp : 0 ≤ t) (tr : t ≤ r) (zp : 0 ≤ z)
    (risk : r < 0.06) (projected : (0.25-t)*(1+u^2)-2*u*z ≤ 4*(r-t)) :
    0.05 < z ∧ (r < 0.03 → 0.18 < z) := by
  have h := gap_floor tp tr (by linarith : r ≤ 0.25) projected
  constructor
  · by_contra! low
    nlinarith
  · intro small
    by_contra! low
    nlinarith

theorem tight_gap {r t u z : ℝ} (tp : 0 ≤ t) (tr : t ≤ r) (zp : 0 ≤ z)
    (risk : r < 0.003) (projected : (0.7-t)*(1+u^2)-2*u*z ≤ 4*(r-t)) :
    0.69 < z := by
  have h := gap_floor tp tr (by linarith : r ≤ 0.7) projected
  by_contra! low
  nlinarith

theorem step_distance {d γ : ℝ} (jump : γ+γ < 5.5*d) :
    (0.05 ≤ γ → 1/55 < d) ∧ (0.18 ≤ γ → 18/275 < d) := by
  constructor <;> intro hp <;> linarith

/-- A negative spectral direction cannot be aligned cheaply even before
training reaches the limit. r is the scale, a and b the row norms. -/
theorem negative_cost {a b γ r : ℝ} (neg : γ ≤ b^2-a^2) :
    r^2/2+γ ≤ (a-r)^2+b^2 := by
  linarith only [neg,sq_nonneg (2*a-r)]

theorem copied_contrast {y n v p : ℝ} (hp : 0 < p) (yn : 0 ≤ y)
    (tri : y ≤ 1.6*n+v) :
    p*y^2 ≤ (1+1.6^2*p)*(n^2+p*v^2) := by
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ yn tri 2) hp.le
  linarith only [h,sq_nonneg (n-1.6*p*v)]

theorem no_negative {y n v p H : ℝ} (hp : 0 < p) (yn : 0 ≤ y)
    (tri : y ≤ 1.6*n+v) (risk : n^2+p*v^2 ≤ 3*H)
    (small : H ≤ 0.001) (mask : 4.5*H ≤ p) : y^2 < 0.69 := by
  have a := copied_contrast hp yn tri
  have b := mul_le_mul_of_nonneg_left risk (by linarith : 0 ≤ 1+1.6^2*p)
  have d := mul_le_mul_of_nonneg_left small hp.le
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [a,b,d,mask,hp]

theorem remaining_dispersion {n y H : ℝ}
    (cost : n^2+0.93^2*y^2 ≤ 3*H) : n^2+y^2 ≤ 3.5*H := by
  linarith [sq_nonneg n,sq_nonneg y]

theorem jensen_constant {J T H : ℝ} (tn : 0 ≤ T)
    (trace : T ≤ 3.5*H) (estimate : J*2.23 ≤ 0.104 * 3.08^2 * T) :
    J ≤ 1.6*H := by linarith

theorem covariance_control {H s a b T : ℝ}
    (root : s^2 = H) (sp : 0 ≤ s) (small : H ≤ 0.001)
    (probe : 0.2*a ≤ 2.75*(0.30*s + 1.6*H))
    (triangle : b ≤ a+T) (trace : T ≤ 3.5*H) :
    b ≤ 5*s := by
  have m : s ≤ 0.032 := by nlinarith
  have h : H ≤ 0.032*s := by nlinarith
  linarith

theorem uniform_fit {H s b T z D q : ℝ} (root : s^2 = H)
    (lower : 0.98 ≤ q) (hD : 0 ≤ D) (nn : 0 ≤ z) (polar : 1.8*z ≤ b)
    (cov : b ≤ 5*s) (trace : T ≤ 3.5*H) (fit : 3*q*D = z^2+T) :
    D ≤ 4*H := by
  have h := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1.8) nn)
    (polar.trans cov) 2
  linarith only [root,fit,h,trace,sq_nonneg s,mul_le_mul_of_nonneg_right lower hD]

theorem fixed_pair {a b c η : ℝ} (left : a^2 ≤ 4*η) (right : b^2 ≤ 4*η)
    (nn : 0 ≤ c) (triangle : c ≤ a+b) : c^2 ≤ 16*η := by
  linarith only [pow_le_pow_left₀ nn triangle 2,left,right,sq_nonneg (a-b)]

end Stable
