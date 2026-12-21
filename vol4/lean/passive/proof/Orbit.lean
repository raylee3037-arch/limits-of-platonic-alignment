import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace PhysicalID
noncomputable section
open Finset
open scoped Classical InnerProductSpace

/-! Fixed reference ports and a binary apparatus with hidden history.
g e is the conditional mean of its whitened reading on the reference port.
No conditional independence of the ports is assumed. -/
variable {X Y E : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

theorem scaled_unit {p : X} (hp : 0 < ‖p‖) : ‖‖p‖⁻¹ • p‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

theorem common_center_iff {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {c : ℝ} (hc : 0 < c) :
    (∃ h : X, ‖h‖ = 1 ∧ c ≤ ⟪x,h⟫_ℝ ∧ c ≤ ⟪y,h⟫_ℝ) ↔
      2*c^2-1 ≤ ⟪x,y⟫_ℝ := by
  have he := norm_add_sq_real x y
  rw [hx,hy] at he
  constructor
  · rintro ⟨h,hh,hx',hy'⟩
    have t := (le_abs_self _).trans (abs_real_inner_le_norm (x+y) h)
    rw [inner_add_left, hh, mul_one] at t
    have le : 2*c ≤ ‖x+y‖ := by linarith
    nlinarith [pow_le_pow_left₀ (by positivity) le 2]
  · intro t
    have le : 2*c ≤ ‖x+y‖ := by nlinarith [norm_nonneg (x+y)]
    have pos : 0 < ‖x+y‖ := by linarith
    refine ⟨_, scaled_unit pos, ?_, ?_⟩
    · rw [real_inner_smul_right,inv_mul_eq_div, le_div_iff₀ pos, inner_add_right,
        real_inner_self_eq_norm_sq,hx]
      nlinarith [mul_le_mul_of_nonneg_right le pos.le]
    · rw [real_inner_smul_right,inv_mul_eq_div, le_div_iff₀ pos, inner_add_right,
        real_inner_self_eq_norm_sq,hy, real_inner_comm x y]
      nlinarith [mul_le_mul_of_nonneg_right le pos.le]

def ResponseFits (S : Set X) (r : ℝ) : Prop :=
  ∃ u : X, ‖u‖ = 1 ∧ ∀ x ∈ S, r ≤ ⟪u,x⟫_ℝ

theorem response_hull_iff [CompleteSpace X] {S : Set X} (hne : S.Nonempty)
    {r : ℝ} (hr : 0 < r) :
    ResponseFits S r ↔ ∀ x ∈ convexHull ℝ S, r ≤ ‖x‖ := by
  constructor
  · rintro ⟨u,hu,h⟩ x hx
    have hm : S ⊆ {y | r ≤ innerₛₗ ℝ u y} := fun y hy => h y hy
    have he : r ≤ ⟪u,x⟫_ℝ :=
      convexHull_min hm (convex_halfSpace_ge (innerₛₗ ℝ u).isLinear r) hx
    exact he.trans (by simpa [hu] using (le_abs_self _).trans (abs_real_inner_le_norm u x))
  · intro h
    let C := closure (convexHull ℝ S)
    have su : S ⊆ C := (subset_convexHull ℝ S).trans subset_closure
    have hc : Convex ℝ C := (convex_convexHull ℝ S).closure
    have hl : C ⊆ {x : X | r ≤ ‖x‖} :=
      closure_minimal (fun x hx => h x hx) (isClosed_le continuous_const continuous_norm)
    obtain ⟨p,hp,eq⟩ := exists_norm_eq_iInf_of_complete_convex
      (hne.mono su) isClosed_closure.isComplete hc (0:X)
    have hrp : r ≤ ‖p‖ := hl hp
    have pos := hr.trans_le hrp
    refine ⟨_, scaled_unit pos, fun x hx => ?_⟩
    have hn := (norm_eq_iInf_iff_real_inner_le_zero hc hp).mp eq x (su hx)
    rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at hn
    rw [real_inner_smul_left, inv_mul_eq_div, le_div_iff₀ pos]
    nlinarith [mul_le_mul_of_nonneg_right hrp pos.le]

def ApparatusFits (J : E → X → Y) (b : E → Y) (c : ℝ) : Prop :=
  ∃ u v : X, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ∀ e, ∃ h : Y, ‖h‖ = 1 ∧
    c ≤ ⟪J e u,h⟫_ℝ ∧ c ≤ ⟪J e v,h⟫_ℝ ∧ c ≤ ⟪b e,h⟫_ℝ

theorem binary_device_iff (J : E → X → Y) (b : E → Y) (g : E → X)
    (hj : ∀ e x, ‖J e x‖ = ‖x‖) (hb : ∀ e, ‖b e‖ = 1)
    (proj : ∀ e x, ⟪J e x,b e⟫_ℝ = ⟪x,g e⟫_ℝ) {c : ℝ} (hc : 0 < c) :
    ApparatusFits J b c ↔ ResponseFits (Set.range g) (2*c^2-1) := by
  constructor
  · rintro ⟨u,v,hu,_,h⟩
    refine ⟨u,hu,?_⟩
    rintro _ ⟨e,rfl⟩
    obtain ⟨p,hp,a,_,d⟩ := h e
    rw [← proj e u]
    exact (common_center_iff ((hj e u).trans hu) (hb e) hc).mp ⟨p,hp,a,d⟩
  · rintro ⟨u,hu,h⟩
    refine ⟨u,u,hu,hu,fun e => ?_⟩
    have t := h (g e) ⟨e,rfl⟩
    rw [← proj e u] at t
    obtain ⟨p,hp,a,d⟩ := (common_center_iff ((hj e u).trans hu) (hb e) hc).mpr t
    exact ⟨p,hp,a,a,d⟩

theorem apparatus_orbit [CompleteSpace X] [Nonempty E]
    (J : E → X → Y) (b : E → Y) (g : E → X)
    (hj : ∀ e x, ‖J e x‖ = ‖x‖) (hb : ∀ e, ‖b e‖ = 1)
    (proj : ∀ e x, ⟪J e x,b e⟫_ℝ = ⟪x,g e⟫_ℝ) {c : ℝ} (hc : 0 < c)
    (tight : 0 < 2*c^2-1) :
    ApparatusFits J b c ↔ ∀ x ∈ convexHull ℝ (Set.range g), 2*c^2-1 ≤ ‖x‖ :=
  (binary_device_iff J b g hj hb proj hc).trans
    (response_hull_iff (Set.range_nonempty g) tight)

#print axioms scaled_unit
#print axioms common_center_iff
#print axioms response_hull_iff
#print axioms binary_device_iff
#print axioms apparatus_orbit

end
end PhysicalID
