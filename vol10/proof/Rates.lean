import Frame
import Mathlib.Tactic.Module

/-! Difference of the three stationary equations. The gradients are polynomials
of degree at most four. The comparison works in any real vector space. -/
namespace Release
noncomputable section

def quartic {V : Type} [AddCommGroup V] [Module ℝ V]
    (a b c d e : V) (p : ℝ) := a+p • b+p^2 • c+p^3 • d+p^4 • e

theorem rate_cancellation {V : Type} [AddCommGroup V] [Module ℝ V]
    (a b c d e : V) (p q : ℝ) :
    q • quartic a b c d e p - p • quartic a b c d e q =
    (q-p) • (a-(p*q) • (c+(p+q) • d+(p^2+p*q+q^2) • e)) := by
  unfold quartic
  module

theorem secant_size {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (up : p ≤ 1/64) (uq : q ≤ 1/64) :
    4+16*(2+2)+16*(p+q)*8+256*(p^2+p*q+q^2)*4 ≤ 73 := by
  have pq := mul_le_mul up uq hq.le (by norm_num)
  nlinarith only [up,uq,pq,mul_le_mul up up hp.le (by norm_num),
    mul_le_mul uq uq hq.le (by norm_num)]

theorem projected_secant {c r p q : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (er : r ≤ c/24) (up : p ≤ 1/64) (uq : q ≤ 1/64) :
    (2+32*(p+q))*(c+r) ≤ (25/8)*c ∧
    (1+16*(p+q))*(2*c+r) ≤ (25/8)*c := by
  have t : p+q ≤ 1/32 := by linarith
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right t (add_nonneg hc hr),er]
  · nlinarith only [mul_le_mul_of_nonneg_right t
      (show 0 ≤ 2*c+r by positivity),hc,er]

theorem coercive_block {r p q c : ℝ} (hq : 0 < q)
    (up : p ≤ 1/64) (uq : q ≤ 1/64) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (cc : c^2 ≤ 3) (est : r ≤ 8*(p*c)/3) :
    93/100 ≤ 1-5*r^2-146*p*q := by
  have e : r ≤ c/24 := by nlinarith only [est,mul_le_mul_of_nonneg_right up hc]
  have h : p*q ≤ 1/64*(1/64) := mul_le_mul up uq hq.le (by norm_num)
  have rp := mul_le_mul e e hr (show 0 ≤ c/24 by positivity)
  nlinarith only [cc,h,rp]

theorem record_separation {s p q c : ℝ} (hp : 0 < p)
    (uq : q ≤ 1/64) (hc : 0 ≤ c) (hs : 79/200*(p*c) ≤ s) :
    3/10*(p*c) ≤ 93/100*s - p*q*(25/8)*c := by
  nlinarith only [hs,mul_le_mul_of_nonneg_right uq (mul_nonneg hp.le hc),
    mul_nonneg hp.le hc]

theorem common_rate_gap {p c d Δ E : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (separation : 3/10*(p*c) ≤ E) (stationary : d*E ≤ p*(7*Δ)) :
    d*c/24 ≤ Δ := by
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [stationary,mul_le_mul_of_nonneg_left separation hd,
    mul_nonneg hd (mul_nonneg hp.le hc)]

theorem different_history_gap {p a b c d Δ s L : ℝ}
    (hb : 0 < b) (ap : a ≤ p) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hΔ : 0 ≤ Δ) (hs : 79/200*(p*c) ≤ s)
    (diff : 3/10*d*c*s ≤ L)
    (lipschitz : L ≤ 25*Real.sqrt 3*b*Δ) :
    a/(400*b)*d*c^2 ≤ Δ := by
  have t : Real.sqrt 3 ≤ 7/4 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have high := mul_le_mul_of_nonneg_right t (mul_nonneg hb.le hΔ)
  have s0 : 79/200*(a*c) ≤ s := by nlinarith [mul_le_mul_of_nonneg_right ap hc]
  have low := mul_le_mul_of_nonneg_left s0 (mul_nonneg hd hc)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ)<400*b)]
  nlinarith only [high,low,lipschitz,diff,mul_nonneg hb.le hΔ]

theorem distinct_exact {c p q : ℝ} (h : p ≠ q) (hc : 0 ≤ c)
    (d : |p-q| * c/24 ≤ 0) : c = 0 := by
  by_contra bad
  have a := abs_pos.mpr (sub_ne_zero.mpr h)
  have b : 0 < c := lt_of_le_of_ne hc (Ne.symm bad)
  exact not_lt.mpr d (by positivity)

end
end Release
