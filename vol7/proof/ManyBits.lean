import MaskRealize
import Mathlib.Tactic.FieldSimp

/-! The integer support, dual bound, active moment inequality and
limiting tariff used in the many-bit example. -/
namespace Suspension
open Finset
noncomputable section

theorem two_sizes (k l : ℕ) :
    (k:ℝ)*(2*l+1-k) ≤ l*(l+1:ℝ) := by
  by_cases h : k ≤ l
  · have j : (k:ℝ) ≤ l := by exact_mod_cast h
    nlinarith
  have j : (l:ℝ)+1 ≤ k := by exact_mod_cast Nat.lt_of_not_ge h
  nlinarith

theorem triple_mode (d k : ℝ) (hd : 4 ≤ d) :
    (d-1)*(d-2) ≤ 3*((k-1)*(k-2)+3*(d-k)*(d-k-1)) := by
  nlinarith [sq_nonneg (4*k-3*d),mul_nonneg (sub_nonneg.mpr hd)
    (show 0≤5*d-4 by linarith)]

theorem mask_rational (d k l : ℝ) :
    (2*l+1-d)*k+k*(d-k)=k*(2*l+1-k) ∧
    d*(2*l+1-d)/2+d*(d-1)/6=d*(3*l+1-d)/3 := by
  constructor <;> ring

variable {I : Type} [Fintype I]

theorem many_lower (p : I → ℝ) (size : I → ℕ) (l : ℕ)
    (A B : I → ℝ) (a b r s h : ℝ)
    (pn : ∀ i,0≤p i) (an : 0≤a) (bn : 0≤b)
    (small : ∀ i,(a*A i+b*B i)*((l:ℝ)*(l+1:ℝ)) =
      (size i:ℝ)*(2*l+1-size i))
    (pos : 0<l) (one : r ≤ ∑ i,p i*A i) (two : s ≤ ∑ i,p i*B i)
    (bill : ∑ i,p i ≤ h) : a*r+b*s ≤ h := by
  have k (i) : a*A i+b*B i ≤ 1 := by
    apply le_of_mul_le_mul_right _ (show 0<(l:ℝ)*(l+1:ℝ) by positivity)
    rw [small i,one_mul]
    exact two_sizes _ _
  have z : a*(∑ i,p i*A i)+b*(∑ i,p i*B i) ≤ ∑ i,p i := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    linarith [mul_le_of_le_one_right (pn i) (k i)]
  exact (add_le_add (mul_le_mul_of_nonneg_left one an)
    (mul_le_mul_of_nonneg_left two bn)).trans (z.trans bill)

theorem moment_square {p g : I → ℝ} {h : ℝ}
    (pn : ∀ i,0 ≤ p i) (mass : ∑ i,p i=h) (hp : 0<h) :
    (∑ i,p i*g i)^2 ≤ h*∑ i,p i*(g i)^2 := by
  let z := ∑ i,p i*g i
  have k : 0 ≤ ∑ i,p i*(h*g i-z)^2 :=
    sum_nonneg fun i _ => mul_nonneg (pn i) (sq_nonneg _)
  have ex i : p i*(h*g i-z)^2 =
      h^2*(p i*(g i)^2)-(2*h*z)*(p i*g i)+z^2*p i := by ring
  simp_rw [ex,sum_add_distrib,sum_sub_distrib,← mul_sum,mass] at k
  apply le_of_mul_le_mul_left _ hp
  change h*z^2 ≤ _
  change 0 ≤ h^2*(∑ i,p i*g i^2)-2*h*z*z+z^2*h at k
  linarith

/-- y is the mean surviving proportion. z is the expected intersection
with a mask under a measure of total mass h. q is the allowed averaged
two-coordinate score divided by the natural pair rate plus y/d. -/
theorem scaling_bound {y z q h : ℝ} (lo : 1/2 ≤ y) (hi : y ≤ 1)
    (cap : 2/3 ≤ q) (hn : 0≤h)
    (single : y-1/2 ≤ z)
    (joint : h*(1-h/2)*y^2+2*(z-h*y/2)^2 ≤ h*q) :
    2*(y-1/2)^2 ≤ h*(q-y*(1-y)) := by
  rcases le_total (h*y/2) (y-1/2) with h1|h1
  · have a : (y-1/2-h*y/2)^2 ≤ (z-h*y/2)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr single) (sub_nonneg.mpr h1)]
    linarith
  · have p := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr lo)
    linarith [mul_nonneg hn (show 0≤q-y/2 by linarith)]

theorem limiting_line (v r : ℝ) (sq : v^2=3/2) :
    2*(1/2-r)^2-(3/4-(3/4+v)*r)*(2/3-r*(1-r))=
      (3/4+v)*r*(r-(1-2*v/3))^2 := by
  linear_combination (r*(1-4*r/3-4*v/9)) * sq

end
end Suspension
