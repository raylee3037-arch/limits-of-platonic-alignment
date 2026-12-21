import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
/-! Sum and difference angle tests. The variables c,s stand for the
cosine and sine of the *other* angle. The stationarity assumptions
specify the two objective derivatives after division by a positive cosine. -/
namespace Relations
noncomputable section

def den (a u v w c s : ℝ) := (a^2+u*v)*c + 2*a + u*w*s
def num (a v w c s : ℝ) := v*c+a+w*s
variable {a u v R S c s x y d : ℝ}

theorem moving_num (ha : 0<a) (hv : 0≤v) (hw : 0≤S) (hc : 0≤c) (hs : 0≤s) :
    0<num a v S c s := by unfold num;positivity

theorem moving_cap (ha : 0<a) (hv : 0≤v) (hw : 0≤S) (hc : 0≤c) (hs : 0≤s)
    (hx : 0≤x) (hu : u+v=2)
    (stat : den a u v S c s * x = R * num a v S c s) : u*x ≤ R := by
  apply le_of_mul_le_mul_right _ (moving_num ha hv hw hc hs)
  have m : u * num a v S c s ≤ den a u v S c s := by
    unfold num den
    have p := congrArg (fun z : ℝ => a*z) hu
    linarith only [p, mul_nonneg ha.le hv,mul_nonneg (sq_nonneg a) hc]
  rw [← stat,mul_right_comm u x]
  exact mul_le_mul_of_nonneg_right m hx

theorem moving_floor (ha : 0<a) (hu : 0≤u) (hv : 0≤v) (hw : 0≤S) (hR : 0≤R)
    (hc : 0≤c) (hs : 0≤s) (sum : u+v=2) (unit : c^2+s^2=1) (tan : y*c=s) (low : v*y≤S)
    (stat : den a u v S c s * x = R * num a v S c s) :
    R ≤ (a+u)*x := by
  have cp : 0≤1-c := by nlinarith only [unit,sq_nonneg s,sq_nonneg (c-1)]
  have z : 1-c ≤ y*s := by
    have m : y*s*c=s^2 := by rw [mul_right_comm,tan,pow_two]
    have dy : 0≤y*s := by
      by_cases e : c=0
      · rw [e,mul_zero] at tan
        rw [← tan,mul_zero]
      · exact nonneg_of_mul_nonneg_left ((sq_nonneg _).trans m.ge)
          (lt_of_le_of_ne hc (Ne.symm e))
    linarith only [m,unit,mul_nonneg dy cp,mul_nonneg hc cp]
  have b : v*(1-c) ≤ S*s := by
    exact (mul_le_mul_of_nonneg_left z hv).trans
      (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right low hs)
  have k : den a u v S c s ≤ (a+u)*num a v S c s := by
    unfold den num
    have he : a*(u+v)=a*2 := congrArg (a*·) sum
    linarith only [he,mul_le_mul_of_nonneg_left b ha.le,mul_nonneg (sq_nonneg a) cp]
  have p : 0 < den a u v S c s := by unfold den;positivity
  apply le_of_mul_le_mul_right _ p
  rw [mul_assoc (a+u),mul_comm x,stat]
  linarith only [mul_le_mul_of_nonneg_left k hR]

theorem mean_tilt (hR : 0≤R) (hS : 0≤S) (hx : 0≤x) (hy : 0≤y)
    (a₁ : R ≤ (a+u)*x) (a₂ : S ≤ (a+v)*y) (b₁ : a+u≤d) (b₂ : a+v≤d) :
    d^2 + R^2 + S^2 ≤ d^2*(1+x^2)*(1+y^2) := by
  have l := a₁.trans (mul_le_mul_of_nonneg_right b₁ hx)
  have r := a₂.trans (mul_le_mul_of_nonneg_right b₂ hy)
  linarith only [mul_self_le_mul_self hR l,mul_self_le_mul_self hS r,sq_nonneg (d*x*y)]

theorem opposite_pair {r s t w p q m n : ℝ}
    (order : (r*p-s*q)*(t*m-w*n)≤0) :
    ((r^2+s^2)*(p^2+q^2)+(t^2+w^2)*(m^2+n^2))/4 ≥ r*p*t*m+s*q*w*n := by
  linarith only [order,sq_nonneg (r*q-s*p),sq_nonneg (t*n-w*m),
                  sq_nonneg (r*p+s*q-t*m-w*n)]

theorem opposite_cost {r s t w p q m n : ℝ}
    (order : (r*p-s*q)*(t*m-w*n)≤0)
    (one : p^2+m^2-2*r*p*t*m ≤ x)
    (two : q^2+n^2-2*s*q*w*n ≤ y) :
    (1-(r^2+s^2)/2)*(p^2+q^2)/2+(1-(t^2+w^2)/2)*(m^2+n^2)/2 ≤ (x+y)/2 := by
  linarith only [opposite_pair order,one,two]

theorem switch_polynomial (z h : ℝ) (e : h^2=(1+z)^2+36*z^2) :
    ((1-z)*h)^2-(2*z+38*z^2)^2=1+30*z^2-224*z^3-1407*z^4 := by
  rw [mul_pow,e]
  ring

end
end Relations
