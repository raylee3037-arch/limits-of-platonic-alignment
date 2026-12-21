import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Suspension
noncomputable section

def alternate (p : ℝ) := (1-p)/(1+p)
def quadrature (p : ℝ) := (1+p^2)/(2*(1+p))
def peak (p : ℝ) := max (alternate p) (quadrature p)

theorem cycle_interval {p : ℝ} (lo : 0≤p) :
    peak p < 5/12 ↔ 7/17 < p ∧ p < 1/2 := by
  unfold peak alternate quadrature
  have h : 0<1+p := by linarith
  have k : 0<2*(1+p) := by positivity
  rw [max_lt_iff,div_lt_iff₀ h,div_lt_iff₀ k]
  constructor
  · rintro ⟨u,v⟩
    refine ⟨by linarith,?_⟩
    by_contra! t
    nlinarith [mul_nonneg (show 0≤p-1/3 by linarith) (sub_nonneg.mpr t)]
  rintro ⟨a,b⟩
  exact ⟨by linarith,by nlinarith [mul_pos (show 0<p-1/3 by linarith) (sub_pos.mpr b)]⟩

theorem cycle_rational :
    alternate (5/12) = 7/17 ∧ peak (5/12)=169/408 ∧
    5/12-peak (5/12)=1/408 ∧ peak (1/2)=5/12 := by
  norm_num [peak,alternate,quadrature,max_def]

theorem cycle_lower {p : ℝ} (lo : 0≤p) :
    Real.sqrt 2-1 ≤ quadrature p := by
  unfold quadrature
  rw [le_div_iff₀ (by positivity : 0<2*(1+p))]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),sq_nonneg (p-(Real.sqrt 2-1))]

theorem peak_optimum {p : ℝ} (lo : 0≤p) :
    Real.sqrt 2-1 ≤ peak p ∧ (peak p = Real.sqrt 2-1 ↔ p=Real.sqrt 2-1) := by
  have k := cycle_lower lo
  have t := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  refine ⟨k.trans (le_max_right _ _),?_⟩
  constructor
  · intro e
    have h : quadrature p ≤ Real.sqrt 2-1 := (le_max_right (alternate p) _).trans e.le
    rw [quadrature, div_le_iff₀ (by positivity : 0<2*(1+p))] at h
    by_contra ne
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
  · intro e
    subst p
    have a : alternate (Real.sqrt 2-1)=Real.sqrt 2-1 := by
      rw [alternate,div_eq_iff (by linarith : 1+(Real.sqrt 2-1)≠0)]
      nlinarith
    have b : quadrature (Real.sqrt 2-1)=Real.sqrt 2-1 := by
      rw [quadrature,div_eq_iff (by linarith : 2*(1+(Real.sqrt 2-1))≠0)]
      nlinarith
    rw [peak,a,b,max_self]

/-- Missing low pair. The Cauchy bound on the two disjoint 
record sets rules out at most five incident public labels. -/
theorem small_support {s t q₁ q₂ : ℝ} (hs : 0≤s) (ht : 0≤t) (e : s+t≤5/2)
    (a : 1 ≤ (1+s)*q₁) (b : 1 ≤ (1+t)*q₂) :
    5/12 < (q₁+q₂)/2 := by
  have hp : 0 < (1+s)*(1+t) := by positivity
  have uv : 4*((1+s)*(1+t)) ≤ (2+s+t)^2 := by nlinarith [sq_nonneg (s-t)]
  have l : 5/6*((1+s)*(1+t)) < 2+s+t := by
    nlinarith [mul_nonneg (show 0 ≤ 2+s+t by linarith) (sub_nonneg.mpr e)]
  have k : 2+s+t ≤ (q₁+q₂)*((1+s)*(1+t)) := by
    have x := mul_le_mul_of_nonneg_right a (show 0 ≤ 1+t by linarith)
    have y := mul_le_mul_of_nonneg_right b (show 0 ≤ 1+s by linarith)
    linear_combination x + y
  linarith [lt_of_mul_lt_mul_right (l.trans_le k) hp.le]

theorem missing_both {a b c d z : ℝ} (h : 2≤a+b+c+d)
    (i : (a+b)/2≤z) (j : (c+d)/2≤z) : 1/2≤z := by linarith

/-- The five non-cycle lower certificates, after taking their
minimum over the sixteen vertices of each affine face. -/
theorem dual_margins :
    (5/12:ℝ)<58513/139656 ∧ (5/12:ℝ)<3921/9025 ∧
    (5/12:ℝ)<246530291/557914500 ∧ (5/12:ℝ)<1/2 ∧
    (5/12:ℝ)<37429219/88486020 := by norm_num

end
end Suspension
