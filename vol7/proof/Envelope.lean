import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! A common tangent for identity, profiled linear and unrestricted
squared predictors. B and C denote the cosine and sine at the comparison
angle. The record amplitude A is the root of the label inertia. -/
namespace Suspension
noncomputable section

def charge (d x : ℝ) := 2*x-d*x^2

theorem tangent_identity {g A B C s t x u P Q : ℝ}
    (gap : g=B-A*C) (p : P*B=g) (q : Q*C=g*A)
    (b : x-u= -2*B*s-s^2) (c : x-u=2*C*t+t^2) :
    (2*g-(B+s)+A*(C+t))^2-g^2-(P+Q)*(x-u) =
      (-s+A*t)^2+P*s^2-Q*t^2 := by
  have a : 2*g-(B+s)+A*(C+t)=g+(-s+A*t) := by linarith
  rw [a]
  linear_combination 2*s*p - 2*t*q - P*b - Q*c

theorem cross_limit {A s t : ℝ} (ha : 0≤A) (hb : A≤1) (small : 16*s^2≤t^2) :
    (-s+A*t)^2 ≤ 25/16*t^2 := by
  have h : (A*t)^2 ≤ t^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  nlinarith [sq_nonneg (4*s+A*t)]

theorem tangent_reserve {g A B C s t x u P Q : ℝ}
    (ha : 0≤A) (hb : A≤1) (hp : P≤1)
    (gap : g=B-A*C) (p : P*B=g) (q : Q*C=g*A)
    (b : x-u= -2*B*s-s^2) (c : x-u=2*C*t+t^2)
    (small : 16*s^2≤t^2) :
    (2*g-(B+s)+A*(C+t))^2-g^2-(P+Q)*(x-u) ≤ (13/8-Q)*t^2 := by
  rw [tangent_identity gap p q b c]
  have h := cross_limit ha hb small
  have v := mul_le_mul_of_nonneg_right hp (sq_nonneg s)
  linarith

theorem charge_line {x u d g A B C s t P Q w : ℝ}
    (ha : 0≤A) (hb : A≤1) (hp : P≤1) (hq : 16/5≤Q)
    (gap : g=B-A*C) (p : P*B=g) (q : Q*C=g*A)
    (b : x-u= -2*B*s-s^2) (c : x-u=2*C*t+t^2)
    (small : 16*s^2≤t^2) (tight : 4*(x-u)^2≤t^2)
    (slope : w*(2-2*d*u)=P+Q) (cost : w*d ≤ (2/5)*(1+Q)) :
    (2*g-(B+s)+A*(C+t))^2 ≤ g^2+w*(charge d x-charge d u) := by
  have h := tangent_reserve ha hb hp gap p q b c small
  have e : w*(charge d x-charge d u) = (P+Q)*(x-u)-w*d*(x-u)^2 := by
    unfold charge
    linear_combination (x-u)*slope
  rw [e]
  have a := mul_le_mul_of_nonneg_right cost (sq_nonneg (x-u))
  have b' := mul_le_mul_of_nonneg_left tight (show 0≤1+Q by linarith)
  have u' := mul_le_mul_of_nonneg_right hq (sq_nonneg t)
  linarith [sq_nonneg t]

theorem farthest_column {u x g A Y r : ℝ} (a : 1/2 ≤ A) (h : 4/5 ≤ g)
    (y : Y ≤ 1) (small : r≤1/4)
    (step : x=r^2) (t : u≤r) :
    (2*g-Y+A*u)^2+(1+A^2)*(x-u^2) ≤ (2*g-Y+A*r)^2 := by
  have h1 : 1/4 ≤ A*(2*g-Y) := by
    have e := mul_le_mul_of_nonneg_right a (show 0≤2*g-Y by linarith)
    linarith
  subst x
  nlinarith [mul_nonneg (sub_nonneg.mpr t)
    (show 0≤2*(A*(2*g-Y))-r-u by linarith)]

theorem two_columns {x y u d g R S w : ℝ} (hw : 0≤w)
    (budget : charge d x+charge d y≤2*charge d u)
    (first : R≤g^2+w*(charge d x-charge d u))
    (second : S≤g^2+w*(charge d y-charge d u)) :
    R+S≤2*g^2 := by linarith [mul_le_mul_of_nonneg_left budget hw]

end
end Suspension
