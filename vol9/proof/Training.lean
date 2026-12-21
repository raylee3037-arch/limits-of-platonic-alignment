import Information

/-! Scalar inequalities behind the per-request Stiefel-frame proof.
The pairing law supplies the norm identities stated in the article. -/
namespace Recall

theorem drift_quadratic {r x y : ℝ} :
    -(9/10)*r^2-22*y^2+x^2+6*x*y+(22/10)*x*r+(66/10)*y*r ≤
    3/2*x^2+16/5*x*r-r^2/3-y^2 := by
  nlinarith only [sq_nonneg (42*y-6*x-66/10*r),sq_nonneg (x+r),
    sq_nonneg x,sq_nonneg r]

theorem drift_floor {r x y : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x)
    (score : (9/5)*x^2 ≤
      -(9/10)*r^2-22*y^2+x^2+6*x*y+(22/10)*x*r+(66/10)*y*r) :
    3*x/32 ≤ r := by
  have h := score.trans drift_quadratic
  rcases hx.eq_or_lt with e|e
  · rw [← e]; simpa using hr
  apply le_of_mul_le_mul_left _ e
  nlinarith only [h, sq_nonneg r,sq_nonneg y]

theorem residual_gap {p g u : ℝ} (hp : 0 < p) (up : p ≤ 1/64)
    (unit : g^2+u^2=1) :
    (((1-p)-8*p^2)^2+4*p^2)*g^2 + 4*p*g*u + 4*p^2*u^2 < (1-p)^2 := by
  have a : 0 ≤ 1-16*p-64*p^2 := by nlinarith
  have b : 0 ≤ (1-p)^2 - 4*p^2 - 9/10 := by nlinarith
  have c : 0 < (p*g)^2 + u^2 := by
    rcases eq_or_ne g 0 with h|h
    · rw [h] at unit ⊢; nlinarith
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero hp.ne' h)) (sq_nonneg u)
  nlinarith only [mul_nonneg a (sq_nonneg (p*g)),mul_nonneg b (sq_nonneg u),
    sq_nonneg (3*p*g-u*2/3),c,sq_nonneg u,congrArg (fun z => (1-p)^2*z) unit]

theorem common_frame_estimate {p r C D : ℝ} (hp : 0 < p) (up : p ≤ 1/64)
    (hr : 0 ≤ r) (hC : 0 ≤ C)
    (eig : (1-p)*r ≤ p*C + (p+16*p^2)*r)
    (polar : D^2 ≤ 2*r^2) :
    D^2 ≤ 4*p^2*C^2 := by
  have h : 3/4 ≤ (1-p) - (p+16*p^2) := by nlinarith
  have e : 3/4*r ≤ p*C := by nlinarith only [eig,mul_le_mul_of_nonneg_right h hr]
  have f := mul_le_mul e e (by positivity) (by positivity)
  nlinarith only [polar,f,sq_nonneg (p*C)]

theorem block_score_gap {a d p s : ℝ} (ord : d < a) (hd : 0 ≤ d)
    (hs : 0 ≤ s) (ub : s ≤ 1) :
    d*s^2 < a ∧ (a - d*s^2)^2 ≤ (a-d*s^2)^2 + 4*(p*s)^2 := by
  have e : s^2 ≤ 1 := by nlinarith
  constructor
  · exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left e hd) ord
  · nlinarith

theorem aligned_iff_hidden {p s : ℝ} (hp : 0 < p) :
    p*s=0 ↔ s=0 := by simp [hp.ne']

end Recall
