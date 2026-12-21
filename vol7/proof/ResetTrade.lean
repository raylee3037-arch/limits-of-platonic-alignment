import ResetGate
/-! Scalar inequalities for the joint reset / conditional-entropy
minimum at the local-pair apparatus. d is the physical spectral loss,
v the budget on cross-class pairs, w on the remaining pairs. -/
namespace Suspension
noncomputable section

theorem reset_tangent {d v : ℝ} (nn : 0≤d) (cap : (1-d)*(1-v)≤7/8) :
    3/31-(896/961)*(v-1/32)-(1024/961)*(v-1/32)^2 ≤ d := by
  rcases le_total v (1/8) with h|h
  · apply le_of_mul_le_mul_left _ (show 0 < 1-v by linarith)
    linarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (v-1/32))]
  nlinarith [sq_nonneg (v-1/8)]

theorem reset_tangent_extra {d v w : ℝ} (nn : 0≤d) (wn : 0≤w)
    (cap : (1-d)*(1-v-w)≤7/8) :
    3/31-(896/961)*(v-1/32)-(1024/961)*(v-1/32)^2 ≤ d+8*w/7 := by
  rcases le_total v (1/8) with h|h
  · apply reset_tangent (by linarith)
    linarith [mul_nonneg (sub_nonneg.mpr h) wn,mul_nonneg nn wn]
  nlinarith [sq_nonneg (v-1/8)]

theorem high_response {d v w : ℝ} (nn : 0≤d) (wn : 0≤w) (vn : 1/32≤v)
    (cap : (1-d)*(1-v-w)≤7/8) :
    3/31-(8/7)*(v-1/32+w) ≤ d := by
  rcases le_total d (3/31) with h|h
  · linarith [mul_nonneg nn (show 0≤v-1/32+w by linarith)]
  linarith

theorem cross_dispersion {a b p : ℝ} (lo : 3/32 ≤ p) (hi : p≤1)
    (sum : a+b=2*p/3)
    (diff : (a-p/3)^2≤2/9*(p-3/32)) :
    (a-1/32)^2+(b-1/32)^2 ≤ 2/3*(p-3/32) := by
  have e : b=2*p/3-a := by linarith
  rw [e]
  linarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

theorem low_response {a b x y d e p q : ℝ} (lo : 3/32 ≤ p)
    (sum : a+b=2*p/3) (wide : (a-1/32)^2+(b-1/32)^2 ≤ 2/3*(p-3/32))
    (dn : 0≤d) (en : 0≤e) (xn : 0≤x) (yn : 0≤y)
    (bill : x+y≤2*q)
    (ca : (1-d)*(1-a-x)≤7/8) (cb : (1-e)*(1-b-y)≤7/8) :
    6/31-(17/12)*(p-3/32)-(16/7)*q ≤ d+e := by
  linarith [reset_tangent_extra dn xn ca,reset_tangent_extra en yn cb]

theorem reset_high_sum {d e f x y z p q : ℝ} (lo : 3/32 ≤ p)
    (dn : 0≤d) (en : 0≤e) (fnn : 0≤f)
    (xn : 0≤x) (yn : 0≤y) (zn : 0≤z)
    (bill : x+y+z≤8*q/3)
    (ca : (1-d)*(1-p/3-x)≤7/8) (cb : (1-e)*(1-p/3-y)≤7/8)
    (cc : (1-f)*(1-p/3-z)≤7/8) :
    9/62-(4/7)*(p-3/32)-(32/21)*q ≤ (d+e+f)/2 := by
  have l : 1/32≤p/3 := by linarith
  linarith [high_response dn xn l ca,high_response en yn l cb,high_response fnn zn l cc]

theorem joint_pair_bill {h p q x y t : ℝ} (lo : 3/32 ≤ p) (qn : 0≤q)
    (bill : p+q≤h) (tn : 0<t) (tp : t≤1/4)
    (high : 9/62-(4/7)*(p-3/32)-(32/21)*q ≤ y)
    (low : 6/31-(17/12)*(p-3/32)-(16/7)*q ≤ x) :
    3/32+t*(21/62) ≤ h+t*(x+y) ∧
    (h+t*(x+y)≤3/32+t*(21/62) → h=3/32 ∧ x+y=21/62) := by
  have m : 21/62-(80/21)*(h-3/32) ≤ x+y := by linarith
  have j := mul_le_mul_of_nonneg_left m tn.le
  have k := mul_nonneg (sub_nonneg.mpr tp) (show 0≤h-3/32 by linarith)
  constructor
  · linarith
  intro z
  have e : h=3/32 := by linarith
  refine ⟨e,le_antisymm ?_ (by linarith)⟩
  exact le_of_mul_le_mul_left (by linarith) tn

theorem unit_quarter : (3/32:ℝ)+(1/4)*(21/62)=177/992 := by norm_num

end
end Suspension
