import Probes
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Binary entropy versus residual variance. Work in nats, so the
conversion to bits is explicit. This is also what converts a
conditional-entropy budget to a lower bound on label inertia. -/
namespace Suspension
noncomputable section
open Real Set Finset

def ray (x t : ℝ) := 1-t*x
def entropyPath (p t : ℝ) :=
  4*p*(1-p)*log (ray (1/2) t) - p*log (ray (1-p) t) - (1-p)*log (ray p t)
def entropyRate (p t : ℝ) :=
  4*p*(1-p)*(-(1/2)/ray (1/2) t) - p*(-(1-p)/ray (1-p) t) - (1-p)*(-p/ray p t)

theorem ray_pos {p t : ℝ} (lo : 0≤p) (hi : p<1) (ht : t≤1) :
    0<ray p t := by unfold ray;nlinarith

theorem ray_derivative (p t : ℝ) (h : 0<ray p t) :
    HasDerivAt (fun z => log (ray p z)) (-p / ray p t) t := by
  have r : HasDerivAt (ray p) (-p) t := by
    convert ((hasDerivAt_id' t).mul_const p).const_sub 1 using 1
    · rfl
    ring
  exact r.log h.ne'

theorem entropy_derivative {p t : ℝ} (lo : 0<p) (hi : p<1) (ht : t≤1) :
    HasDerivAt (entropyPath p) (entropyRate p t) t := by
  have a := ray_derivative _ _ (ray_pos lo.le hi ht)
  have b := ray_derivative _ _ (ray_pos (sub_nonneg.mpr hi.le) (by linarith) ht)
  have c := ray_derivative _ _ (ray_pos (by norm_num : (0:ℝ)≤1/2) (by norm_num) ht)
  exact ((c.const_mul (4*p*(1-p))).sub (b.const_mul p)).sub (a.const_mul (1-p))

theorem reciprocal_gap {x y : ℝ} (a : 0<x) (b : 0<y) :
    0 ≤ 1/x + 1/y - 4/(x+y) := by
  have r : 0<x+y := by linarith
  have e : 1/x + 1/y - 4/(x+y) = (x-y)^2/(x*y*(x+y)) := by field_simp;ring
  rw [e]
  positivity

theorem entropy_rate_nonneg {p t : ℝ} (lo : 0<p) (hi : p<1) (ht : t≤1) :
    0≤entropyRate p t := by
  have a := ray_pos lo.le hi ht
  have b := ray_pos (sub_nonneg.mpr hi.le) (by linarith) ht
  have e : entropyRate p t = p*(1-p)*(1/ray p t + 1/ray (1-p) t -
      4/(ray p t+ray (1-p) t)) := by
    rw [show ray p t+ray (1-p) t=2*ray (1/2) t by unfold ray;ring]
    unfold entropyRate
    ring
  rw [e]
  exact mul_nonneg (mul_nonneg lo.le (sub_nonneg.mpr hi.le)) (reciprocal_gap a b)

theorem entropy_quadratic (p : ℝ) (lo : 0≤p) (hi : p≤1) :
    4*p*(1-p)*log 2 ≤ binEntropy p := by
  rcases lo.eq_or_lt with e|x
  · rw [← e];simp
  rcases hi.eq_or_lt with e|y
  · rw [e];simp
  have h : MonotoneOn (entropyPath p) (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun t ht => (entropy_derivative x y ht.2).continuousAt.continuousWithinAt
    · exact fun t ht => (entropy_derivative x y (interior_subset ht).2).differentiableAt.differentiableWithinAt
    intro t ht
    have e : t≤1 := (interior_subset ht).2
    rw [(entropy_derivative x y e).deriv]
    exact entropy_rate_nonneg x y e
  have r := h (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have k : 1-(1/2:ℝ) = 2⁻¹ := by norm_num
  simp only [entropyPath,ray,zero_mul,sub_zero,log_one,mul_zero,k,log_inv,one_mul,
    sub_sub_cancel] at r
  simp only [binEntropy,log_inv]
  linarith

theorem posterior_entropy {R : Type} [Fintype R] (μ v : R → ℝ) (nn : ∀ r, 0≤μ r)
    (mass : ∑ r, μ r=1) (lo : ∀ r, -1≤v r) (hi : ∀ r, v r≤1) :
    (1-∑ r, μ r*(v r)^2)*log 2 ≤ ∑ r, μ r*binEntropy ((1+v r)/2) := by
  have e : (1-∑ r, μ r*(v r)^2)*log 2 =
      ∑ r, μ r*(4*((1+v r)/2)*(1-(1+v r)/2)*log 2) := by
    conv_lhs => lhs; lhs; rw [← mass]
    rw [← sum_sub_distrib,sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  rw [e]
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (entropy_quadratic _ (by linarith [lo i]) (by linarith [hi i])) (nn i)

end
end Suspension
