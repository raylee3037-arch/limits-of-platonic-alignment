import Information
import Mathlib.Analysis.InnerProductSpace.Basic

/-! The split into fluctuations within the matched deployment event
and fluctuations across the events themselves. -/
namespace Release
noncomputable section
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem optimal_expansion (g e u v : E) (a m r y : ℝ)
    (pem : ‖g‖^2=m-r^2) (drop : ⟪g,e⟫_ℝ = -16*y^2)
    (reciprocal : ⟪g,v⟫_ℝ = ⟪e,u⟫_ℝ) :
    ‖a • g + e + v‖^2 - m*a^2 =
      -(a^2*r^2)-32*a*y^2+‖e‖^2+2*a*⟪e,u⟫_ℝ+2*⟪e,v⟫_ℝ+‖v‖^2 := by
  simp only [norm_add_sq_real,inner_add_left,real_inner_smul_left,drop,reciprocal,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,pem]
  ring

theorem frame_high {a r x y s e u v c : ℝ}
    (la : 63/64 ≤ a) (ha : a ≤ 1)
    (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s)
    (he : e ≤ x^2+(3*y/8)^2) (hu : u ≤ x*s+3*y*r/8)
    (hv : v ≤ (r/50)^2) (hc : c ≤ (x+3*y/8)*(r/50)) :
    -(a^2*r^2)-32*a*y^2+e+2*a*u+2*c+v ≤
      101/100*x^2+2*x*s-3/4*r^2-30*y^2 := by
  have aa : (63/64)^2 ≤ a^2 := by nlinarith
  have C := mul_le_mul_of_nonneg_right aa (sq_nonneg r)
  have D := mul_le_mul_of_nonneg_right la (sq_nonneg y)
  have U : a*u ≤ x*s+3*y*r/8 := by
    apply le_trans (mul_le_mul_of_nonneg_left hu (show 0 ≤ a by linarith))
    exact mul_le_of_le_one_left (by positivity) ha
  nlinarith only [C,D,U,he,hv,hc,sq_nonneg (x-2*r),sq_nonneg (y-2/5*r),
    mul_nonneg hy hr,sq_nonneg r,sq_nonneg y]

theorem optimal_forces_record {x s r y : ℝ} (hx : 0 ≤ x)
    (hs : 0 ≤ s) (sr : s ≤ r)
    (score : 9/5*x^2 ≤ 101/100*x^2+2*x*s-3/4*r^2-30*y^2) :
    79/200*x ≤ s ∧ r ≤ 8*x/3 ∧ y^2 ≤ x^2/49 := by
  have h := mul_le_mul_of_nonneg_left sr hx
  have hr : 0 ≤ r := hs.trans sr
  refine ⟨?_,?_,?_⟩
  · rcases hx.eq_or_lt with z|z
    · rw [←z]; simpa using hs
    apply le_of_mul_le_mul_left _ z
    nlinarith only [score,sq_nonneg r,sq_nonneg y]
  · rcases hr.eq_or_lt with z|z
    · rw [←z]; positivity
    apply le_of_mul_le_mul_left _ z
    nlinarith only [score,h,sq_nonneg x,sq_nonneg y]
  · nlinarith only [score,h,sq_nonneg (3*r-4*x),sq_nonneg x]

theorem fixed_upper {p C r D y : ℝ}
    (hp : 0 < p) (up : p ≤ 1/64) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (rr : r ≤ 8*(p*C)/3) (yy : y^2 ≤ (p*C)^2/49)
    (angles : D^2 ≤ 2*r^2 + 4*y^2/p^2) : D^2 ≤ C^2/9 := by
  have h1 : r ≤ C/24 := by nlinarith only [rr,mul_le_mul_of_nonneg_right up hC]
  have h2 : 4*y^2/p^2 ≤ 4*C^2/49 := by
    apply (div_le_iff₀ (by positivity : 0 < p^2)).2
    linarith only [yy]
  nlinarith only [angles,h2,mul_le_mul h1 h1 hr (show 0 ≤ C/24 by positivity),sq_nonneg C]

theorem agreement_gap (x y : E) {ρ : ℝ} (hr : 0 ≤ ρ)
    (cov : ⟪x,y⟫_ℝ ≤ ρ*‖x‖*‖y‖) :
    (1-ρ)*(‖x‖^2+‖y‖^2) ≤ ‖x-y‖^2 := by
  rw [norm_sub_sq_real]
  nlinarith only [cov,mul_nonneg hr (sq_nonneg (‖x‖-‖y‖))]

theorem necessity_from_agreement {s t x y p ρ : ℝ}
    (hp : 0 < p) (gap : ρ < 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (sx : 79/200*(p*x) ≤ s) (ty : 79/200*(p*y) ≤ t)
    (zero : (1-ρ)*(s^2+t^2) ≤ 0) : x=0 ∧ y=0 := by
  have h : s^2+t^2 ≤ 0 := nonpos_of_mul_nonpos_right zero (by linarith)
  have hs : s = 0 := by nlinarith [sq_nonneg t]
  have ht : t = 0 := by nlinarith [sq_nonneg s]
  constructor
  · nlinarith
  · nlinarith

theorem erasure_contraction {q s m b : ℝ} (hq : 0 ≤ q) (h1 : q ≤ 1) :
    q^2*(s-m^2) ≤ q*(q*s+(1-q)*b^2) := by
  nlinarith only [sq_nonneg (q*m),mul_nonneg (mul_nonneg hq (sub_nonneg.mpr h1)) (sq_nonneg b)]

end
end Release
