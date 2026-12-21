import Posterior
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! On a pair of contrasting atoms the entropy deficit in bits is bounded by the
square of the contrast. Two applications of the mean value theorem on each
side suffice, so no series at an endpoint is needed. -/
namespace Release
noncomputable section
open Real Set Finset

def defect (t : ℝ) :=
  (1+t)*log (1+t)+(1-t)*log (1-t)-2*log 2*t^2
def slopeD (t : ℝ) := log (1+t)-log (1-t)-4*log 2*t
def accel (t : ℝ) := 2/(1-t^2)-4*log 2

theorem defect_continuous : Continuous defect := by
  have a : Continuous (fun t : ℝ => 1+t) := continuous_const.add continuous_id
  have b : Continuous (fun t : ℝ => 1-t) := continuous_const.sub continuous_id
  exact (a.mul_log.add b.mul_log).sub (continuous_const.mul (continuous_id.pow 2))

theorem defect_slope {x : ℝ} (a : 0 ≤ x) (b : x < 1) :
    HasDerivAt defect (slopeD x) x := by
  have f : HasDerivAt (fun t : ℝ => 1+t) 1 x := (hasDerivAt_id' x).const_add 1
  have g : HasDerivAt (fun t : ℝ => 1-t) (-1) x := (hasDerivAt_id' x).const_sub 1
  have h := (((hasDerivAt_mul_log (by linarith : 1+x ≠ 0)).comp x f).add
    ((hasDerivAt_mul_log (by linarith : 1-x ≠ 0)).comp x g)).sub
    (((hasDerivAt_id' x).pow 2).const_mul (2*log 2))
  convert h using 1
  · rfl
  simp only [slopeD,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem slopeD_deriv {x : ℝ} (a : 0 ≤ x) (b : x < 1) :
    HasDerivAt slopeD (accel x) x := by
  have f : HasDerivAt (fun t : ℝ => 1+t) 1 x := (hasDerivAt_id' x).const_add 1
  have g : HasDerivAt (fun t : ℝ => 1-t) (-1) x := (hasDerivAt_id' x).const_sub 1
  have p : 1+x ≠ 0 := by linarith
  have q : 1-x ≠ 0 := by linarith
  have h := ((f.log p).sub (g.log q)).sub ((hasDerivAt_id' x).const_mul (4*log 2))
  convert h using 1
  · rfl
  unfold accel
  rw [show 1-x^2 = (1-x)*(1+x) by ring]
  field_simp
  ring

theorem defect_bound {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : defect t ≤ 0 := by
  have f0 : defect 0 = 0 := by norm_num [defect]
  have f1 : defect 1 = 0 := by norm_num [defect]
  have d0 : slopeD 0 = 0 := by norm_num [slopeD]
  rcases ht.eq_or_lt with e|u
  · rw [← e,f0]
  rcases ht'.eq_or_lt with e|v
  · rw [e,f1]
  by_contra! gt
  obtain ⟨x,hx,dx⟩ := exists_hasDerivAt_eq_slope defect slopeD u defect_continuous.continuousOn
    (fun y hy => defect_slope hy.1.le (hy.2.trans v))
  obtain ⟨y,hy,dy⟩ := exists_hasDerivAt_eq_slope defect slopeD v defect_continuous.continuousOn
    (fun z hz => defect_slope (u.trans hz.1).le hz.2)
  have fx : 0 < slopeD x := by rw [dx,f0,sub_zero,sub_zero]; exact div_pos gt u
  have fy : slopeD y < 0 := by
    rw [dy,f1]; exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr v)
  have xy := hx.2.trans hy.1
  have cont : ContinuousOn slopeD (Icc 0 y) := fun z hz =>
    (slopeD_deriv hz.1 (hz.2.trans_lt hy.2)).continuousAt.continuousWithinAt
  obtain ⟨r,hr,dr⟩ := exists_hasDerivAt_eq_slope slopeD accel hx.1
    (cont.mono (Icc_subset_Icc_right xy.le))
    (fun z hz => slopeD_deriv hz.1.le (hz.2.trans (xy.trans hy.2)))
  obtain ⟨s,hs,ds⟩ := exists_hasDerivAt_eq_slope slopeD accel xy
    (cont.mono (Icc_subset_Icc_left hx.1.le))
    (fun z hz => slopeD_deriv (hx.1.trans hz.1).le (hz.2.trans hy.2))
  have gr : 0 < accel r := by rw [dr,d0,sub_zero,sub_zero]; exact div_pos fx hx.1
  have gs : accel s < 0 := by
    rw [ds]; exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr xy)
  have rs := hr.2.trans hs.1
  have L : accel r ≤ accel s := by
    have sr := hr.1.trans rs
    have ss := hs.2.trans hy.2
    have a : 0 < 1-s^2 := by nlinarith
    have e : 1-s^2 ≤ 1-r^2 := by nlinarith [hr.1]
    exact sub_le_sub (div_le_div_of_nonneg_left (by norm_num) a e) le_rfl
  exact not_lt_of_ge L (gs.trans gr)

theorem binary_square {t : ℝ} (lo : -1 ≤ t) (hi : t ≤ 1) :
    (1+t)*log (1+t)+(1-t)*log (1-t) ≤ 2*log 2*t^2 := by
  rcases le_total 0 t with h|h
  · exact sub_nonpos.mp (defect_bound h hi)
  have u := defect_bound (neg_nonneg.mpr h) (by linarith : -t ≤ 1)
  simp only [defect,sub_neg_eq_add,← sub_eq_add_neg,neg_sq] at u
  linarith only [u]

def tilt (v : Word → ℝ) (x : Word) := 64*v x - 1

theorem paired_entropy {v : Word → ℝ} (h : Flat v) :
    6*log 2 - ent v ≤ log 2 * ((∑ x, tilt v x ^ 2)/64) := by
  let g : Word → ℝ := fun x => (64*v x)*log (64*v x)
  have a (x : Word) : g x + g (shift x) ≤ 2*log 2*(tilt v x)^2 := by
    have lo : -1 ≤ tilt v x := by unfold tilt; linarith only [h.nonneg x]
    have hi : tilt v x ≤ 1 := by unfold tilt; linarith only [atom_cap h x]
    have e := binary_square lo hi
    rw [show 1+tilt v x = 64*v x by unfold tilt; ring,
        show 1-tilt v x = 64*v (shift x) by unfold tilt; linarith only [shift_cap h x]] at e
    exact e
  have o := sum_le_sum (s:=univ) (fun x _ => a x)
  have f : ∑ x, g (shift x) = ∑ x, g x :=
    Equiv.sum_comp (Equiv.addRight (1,1,1)) g
  rw [sum_add_distrib,f,← mul_sum] at o
  have e (x : Word) : g x = 64*log 64*v x + 64*(v x*log (v x)) := by
    by_cases z : v x = 0
    · simp [g,z]
    dsimp [g]
    rw [log_mul (by norm_num) z]
    ring
  simp only [e,sum_add_distrib,← mul_sum,h.one] at o
  have t : log 64 = 6*log 2 := by
    rw [show (64:ℝ) = 2^6 by norm_num,log_pow]
    norm_num
  rw [t] at o
  unfold ent
  linarith only [o]

end
end Release
