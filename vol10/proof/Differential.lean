import Rates

/-! A checkable Hilbert-space certificate for the two-rate test. The residual
polynomial is evaluated at one optimizer, expressed in fixed column coordinates. -/
namespace Release
noncomputable section
open scoped InnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def curvature (c d e : V) (p q : ℝ) : V :=
  c+(p+q) • d+(p^2+p*q+q^2) • e

theorem stationary_secant (a b c d e : V) (p q : ℝ)
    (h : quartic a b c d e p = 0) :
    |p-q| * ‖a-(p*q) • curvature c d e p q‖ = |p| * ‖quartic a b c d e q‖ := by
  have z := congrArg (fun w : V => ‖w‖) (rate_cancellation a b c d e p q)
  rw [h,smul_zero,zero_sub,norm_neg,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_sub_comm q p] at z
  exact z.symm

theorem separation_inner (a c d e z : V) {p q h : ℝ} (hp : 0 < p)
    (uq : q ≤ 1/64) (hc : 0 ≤ h)
    (hz : 79/200*(p*h) ≤ ‖z‖)
    (mult : ⟪z,a-(p*q) • curvature c d e p q⟫_ℝ ≤
      -(93/100)*‖z‖^2+‖z‖*(p*q*((25/8)*h))) :
    3/10*(p*h) ≤ ‖a-(p*q) • curvature c d e p q‖ := by
  rcases hc.eq_or_lt with H|H
  · rw [←H,mul_zero,mul_zero]; exact norm_nonneg _
  have nz : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
  have t := record_separation hp uq hc hz
  have j := real_inner_le_norm z (-(a-(p*q) • curvature c d e p q))
  rw [inner_neg_right,norm_neg] at j
  apply le_of_mul_le_mul_left _ nz
  nlinarith only [j,mult,mul_le_mul_of_nonneg_left t nz.le]

theorem two_rates (a b c d e z : V) {p q h δ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (up : p ≤ 1/64) (uq : q ≤ 1/64)
    (hc : 0 ≤ h) (small : h^2 ≤ 3)
    {r y : ℝ} (hr : ‖z‖ ≤ r)
    (score : 9/5*(p*h)^2 ≤ 101/100*(p*h)^2+2*(p*h)*‖z‖-3/4*r^2-30*y^2)
    (mult : ⟪z,a-(p*q) • curvature c d e p q⟫_ℝ ≤
      -(1-5*r^2-146*p*q)*‖z‖^2+‖z‖*(p*q*((25/8)*h)))
    (stationary : quartic a b c d e p = 0)
    (comparison : ‖quartic a b c d e q‖ ≤ 7*δ) :
    |p-q| * h/24 ≤ δ := by
  obtain ⟨hz,rr,_⟩ := optimal_forces_record (x:=p*h) (by positivity) (norm_nonneg z) hr score
  have coe := coercive_block hq up uq ((norm_nonneg z).trans hr) hc small rr
  have sep := separation_inner a c d e z hp uq hc hz (by
    nlinarith only [mult,mul_le_mul_of_nonneg_right coe (sq_nonneg ‖z‖)])
  apply common_rate_gap hp hc (abs_nonneg _) sep
  rw [stationary_secant a b c d e p q stationary,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left comparison hp.le

omit [InnerProductSpace ℝ V] in
theorem gradient_lipschitz {F G U W x y : V} {δ : ℝ}
    (op : ‖(x-y)‖ ≤ ‖F-G‖+2*‖U-W‖)
    (variation : ‖F-G‖ ≤ 3*δ) (change : ‖U-W‖ ≤ 2*δ)
    (stationary : y=0) : ‖x‖ ≤ 7*δ := by
  rw [stationary,sub_zero] at op
  linarith

end
end Release
