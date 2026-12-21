import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt

/-! Sliced empirical characteristic statistic at one frequency.
The interval computation for the sixteen cosine margins lives in shear.py. -/
namespace Stable
noncomputable section

def ep (B φ x y : ℝ) := 1+(B-1)*(x^2+y^2)-2*B*φ*x+B*φ^2

theorem ep_difference (B φ x y a : ℝ) :
    ep B φ x y - ep B φ a 0 =
    (B-1)*((x-a)^2+y^2)+2*((B-1)*a-B*φ)*(x-a) := by
  unfold ep
  ring

theorem ep_min (B φ x y a : ℝ) (p : 1 < B) (q : 0 ≤ (B-1)*a-B*φ)
    (u : a ≤ x) : ep B φ a 0 ≤ ep B φ x y := by
  rw [← sub_nonneg,ep_difference]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr p.le)
    (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (mul_nonneg (mul_nonneg (by norm_num) q) (sub_nonneg.mpr u))

theorem ep_equal (B φ x y a : ℝ) (p : 1 < B) (q : 0 ≤ (B-1)*a-B*φ)
    (u : a ≤ x) : ep B φ x y = ep B φ a 0 ↔ x=a ∧ y=0 := by
  constructor
  · intro h
    have h0 := ep_difference B φ x y a
    rw [h,sub_self] at h0
    have d := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) q) (sub_nonneg.mpr u)
    have e : (x-a)^2+y^2=0 := by
      by_contra bad
      have t := mul_pos (sub_pos.mpr p)
        (lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm bad))
      linarith
    constructor <;> nlinarith [sq_nonneg (x-a),sq_nonneg y]
  rintro ⟨rfl,rfl⟩
  rfl

theorem tied_first_bit {x y u v : ℝ} (hp : x^2 = 1) (hq : y^2 = 1)
    (hr : u^2 = 1) (hs : v^2 = 1) (bal : x+y+u+v=0) (g : ℝ → ℝ)
    (hx : g x = x) (hu : g u = v) (hv : g v = u) :
    y=x ∧ u= -x ∧ v= -x := by
  have ux : u=x ∨ u= -x := sq_eq_sq_iff_eq_or_eq_neg.mp (hr.trans hp.symm)
  have vx : v=x ∨ v= -x := sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans hp.symm)
  have uv : u=v := by
    rcases ux with e|e
    · rw [e] at hu
      exact (e.trans hx.symm).trans hu
    rcases vx with d|d
    · rw [d] at hv
      exact (hv.symm.trans hx).trans d.symm
    exact e.trans d.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hq.trans hp.symm) with l|l
  · exact ⟨l,by linarith,by linarith⟩
  have eq : u=0 := by linarith
  rw [eq] at hr
  norm_num at hr

theorem tiny_interval_slope {δ r : ℝ} (p : 0 < δ) (h : r=(1-δ)/δ) :
    -(1/2-δ) + r*δ = 1/2 ∧ -1/2+r*δ = 1/2 - δ := by
  rw [h,div_mul_cancel₀ _ p.ne']
  constructor <;> ring

end
end Stable
