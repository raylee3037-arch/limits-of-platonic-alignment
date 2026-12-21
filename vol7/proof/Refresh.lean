import Independent
import ApproxRows
/-! Construct a private positive-pair table by a reset of hidden digits.
A deterministic color visible at both draws gives a top private predictor. -/
namespace Suspension
noncomputable section
open Finset Align Approx
variable {U R : Type} [Fintype R] [Fintype U]
variable {a : U → ℝ} {b : R → ℝ} {w : U → R → ℝ} {s : ℝ}

structure Evidence (a : U → ℝ) (b : R → ℝ) (w : U → R → ℝ) : Prop where
  n : ∀ u, 0≤a u
  m : ∀ r, 0<b r
  mass : ∑ r, b r=1
  ok : ∀ u r, 0≤w u r
  row : ∀ u, ∑ r, w u r=1
  col : ∀ r, ∑ u, a u*w u r=b r

theorem refresh_law (v : Evidence a b w) (lo : 0≤s) (hi : s≤1) :
    PositivePairs b (renew a b w s) := by
  constructor
  · intro r t
    exact add_nonneg
      (mul_nonneg lo (sum_nonneg fun u _ => mul_nonneg
        (mul_nonneg (v.n u) (v.ok _ _)) (v.ok _ _)))
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hi) (v.m _).le) (v.m _).le)
  · intro r t
    have A : twoCopies a w r t=twoCopies a w t r :=
      sum_congr rfl fun u _ => by ring
    rw [renew,renew,A];ring
  · intro r
    have A : (∑ t, twoCopies a w r t)=b r := by
      unfold twoCopies
      rw [sum_comm]
      simp only [← mul_sum,v.row,mul_one,v.col]
    simp only [renew,sum_add_distrib,← mul_sum,A,v.mass]
    ring

theorem refresh_psd (v : Evidence a b w) (lo : 0≤s) (hi : s≤1) :
    PSDtable (renew a b w s) := by
  intro g
  have e : tableScore (renew a b w s) g =
      s * tableScore (twoCopies a w) g + (1-s)*wt b g*wt b g := by
    unfold tableScore renew wt
    simp only [sum_mul,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro t _
    ring
  rw [e,two_copy_score,mul_assoc (1-s),← sq]
  exact add_nonneg (mul_nonneg lo (sum_nonneg fun u _ => mul_nonneg (v.n u) (sq_nonneg _)))
    (mul_nonneg (sub_nonneg.mpr hi) (sq_nonneg _))

theorem refresh_average (v : Evidence a b w) (g : R → ℝ) :
    quad a (send w g) ≤ quad b g := by
  have m : ∑ u, a u*(∑ r, w u r*(g r)^2)=quad b g := by
    simp only [quad,mul_sum,← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul,v.col]
  rw [← m]
  exact sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_left (average_square (v.ok u) (v.row u) g) (v.n u)

theorem refresh_cap (v : Evidence a b w) (lo : 0≤s) :
    UpperAt b (renew a b w s) s := by
  intro g h
  rw [renew_score a b w s g h]
  exact mul_le_mul_of_nonneg_left (refresh_average v g) lo

theorem saved_color (v : Evidence a b w) (g : R → ℝ) (f : U → ℝ)
    (same : ∀ u r, w u r≠0 → g r=f u) :
    quad a (send w g)=quad b g := by
  have e (u : U) : (send w g u)^2=∑ r, w u r*(g r)^2 := by
    have i (r) : w u r*g r=w u r*f u := by
      by_cases h : w u r=0
      · simp [h]
      rw [same u r h]
    have j (r) : w u r*(g r)^2=w u r*(f u)^2 := by
      by_cases h : w u r=0
      · simp [h]
      rw [same u r h]
    simp only [send,i,j,← sum_mul,v.row,one_mul]
  simp only [quad,e,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,v.col]

theorem refresh_attains {D : Type} [Fintype D] [Nonempty D] (m : ℕ)
    (size : m+1≤Fintype.card D) (v : Evidence a b w) (s : ℝ)
    (color : R → D) (live : Function.Surjective color) (label : U → D)
    (eq : ∀ u r, w u r≠0 → color r=label u) :
    ∃ g : R → Vec m, Reaches b (renew a b w s) s g := by
  obtain ⟨h,hh⟩ := (white_iff (mass_pos v.m live) m).mpr size
  have ok := (white_comp b color h).mpr hh
  refine ⟨h ∘ color,ok,fun j => ?_⟩
  obtain ⟨cen,unit⟩ := white_scalar ok j
  have u := saved_color v (atCol (h ∘ color) j) (fun x => h (label x) j)
    (fun i r nw => by simp [atCol,eq i r nw])
  rw [renew_score _ _ _ _ _ cen,u,unit,mul_one]

end
end Suspension
