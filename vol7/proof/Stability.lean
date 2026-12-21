import Separation
import Mathlib.Analysis.Real.Sqrt

namespace Suspension
noncomputable section
open Real

/-! Polar singular values in two dimensions. The residual with conditional
mean zero has no cross-site contribution. The remaining common modes give
the extra variable h in this upper bound. -/
def tilt (x : ℝ) := 1-Real.sqrt (1-x)

theorem polar_penalty (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (ea : a≤1) (eb : b≤1)
    (bound : (1-a^2)+(1-b^2) ≤ 1) :
    1-a+(1-b) ≤ tilt ((1-a^2)+(1-b^2)) := by
  have g : 1 ≤ a+b := by nlinarith
  have h : Real.sqrt (1-((1-a^2)+(1-b^2))) ≤ a+b-1 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith,by nlinarith [mul_nonneg (sub_nonneg.mpr ea) (sub_nonneg.mpr eb)]⟩
  unfold tilt
  linarith

theorem tilt_increment (x t : ℝ) (lo : 0≤x) (hi : t≤1) (ord : x≤t) :
    tilt x+(t-x)/2 ≤ tilt t := by
  have e := Real.sqrt_le_sqrt (show 1-t ≤ 1-x by linarith)
  have u : Real.sqrt (1-x) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have a := Real.sq_sqrt (show 0 ≤ 1-x by linarith)
  have b := Real.sq_sqrt (show 0 ≤ 1-t by linarith)
  unfold tilt
  nlinarith [mul_nonneg (sub_nonneg.mpr e)
    (show 0 ≤ 2-Real.sqrt (1-t)-Real.sqrt (1-x) by linarith)]

theorem with_common {h x t gap k : ℝ} (hg : 0<gap) (hk : gap≤k) (hh : 0≤h)
    (lo : 0≤x) (hi : t≤1) (paid : gap*x+k*h ≤ gap*t) :
    tilt x+h/2 ≤ tilt t := by
  have r : x+h ≤ t := by
    apply le_of_mul_le_mul_left _ hg
    linarith [mul_le_mul_of_nonneg_right hk hh]
  linarith [tilt_increment x t lo hi (by linarith)]

theorem site_bound {a b h t gap k : ℝ} (ha : 0≤a) (hb : 0≤b) (ea : a≤1) (eb : b≤1)
    (hg : 0<gap) (hk : gap≤k) (hh : 0≤h) (hi : t≤1)
    (paid : gap*((1-a^2)+(1-b^2))+k*h ≤ gap*t) :
    2-(a+b)+h/2 ≤ tilt t := by
  have x : 0≤(1-a^2)+(1-b^2) := by nlinarith
  have y : (1-a^2)+(1-b^2) ≤ t := by
    apply le_of_mul_le_mul_left _ hg
    linarith [mul_nonneg (hg.le.trans hk) hh]
  linarith [polar_penalty _ _ ha hb ea eb (y.trans hi),with_common hg hk hh x hi paid]

theorem pair_bound {a b h i t xy residual : ℝ}
    (l : 2-a+h/2 ≤ tilt t) (r : 2-b+i/2 ≤ tilt t)
    (product_lower : a+b-2 ≤ xy) (mean_lower : -(h+i)/2 ≤ residual) :
    2-(xy+residual) ≤ 2*tilt t := by linarith

theorem invert_pair {t e : ℝ} (ht : t≤1) (he : e≤2) :
    2*tilt t ≤ e ↔ t≤e-e^2/4 := by
  have a := Real.sq_sqrt (show 0≤1-t by linarith)
  have b := Real.sqrt_nonneg (1-t)
  unfold tilt
  constructor
  · intro h
    nlinarith [mul_nonneg (show 0≤Real.sqrt (1-t)-(1-e/2) by linarith)
      (show 0≤Real.sqrt (1-t)+(1-e/2) by linarith)]
  · intro h
    by_contra! z
    nlinarith [mul_pos (show 0<1-e/2-Real.sqrt (1-t) by linarith)
      (show 0<1-e/2+Real.sqrt (1-t) by linarith)]

theorem private_witness {e : ℝ} (lo : 0<e) (hi : 2*e≤1) :
    e < tilt (2*e) := by
  have a := Real.sq_sqrt (show 0≤1-2*e by linarith)
  have b := Real.sqrt_nonneg (1-2*e)
  unfold tilt
  by_contra! h
  nlinarith [sq_pos_of_pos lo,mul_nonneg (show 0≤Real.sqrt (1-2*e)-(1-e) by linarith)
    (show 0≤Real.sqrt (1-2*e)+(1-e) by linarith)]

theorem error_forces_hit {e p : ℝ} (h : 2-2*Real.sqrt p≤e) (t : e≤2) (s : 0≤p) :
    (1-e/2)^2 ≤ p := by
  rw [← Real.sq_sqrt s]
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

end
end Suspension
