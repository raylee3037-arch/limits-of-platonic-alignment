import Orbit
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace ActiveID
noncomputable section
open Finset
open scoped Classical InnerProductSpace

open PhysicalID

def cone (a b c : ℝ) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ a*u^2 + 2*c*u*v + b*v^2

theorem cone_iff (a b c : ℝ) :
    cone a b c ↔ 0 ≤ a ∧ 0 ≤ b ∧ (0 ≤ c ∨ c^2 ≤ a*b) := by
  constructor
  · intro h
    have ha : 0 ≤ a := by simpa using h 1 0 zero_le_one le_rfl
    have hb : 0 ≤ b := by simpa using h 0 1 le_rfl zero_le_one
    refine ⟨ha,hb,or_iff_not_imp_left.mpr fun hc => ?_⟩
    have pos : 0 < a+b-2*c := by linarith
    have e := h (b-c) (a-c) (by linarith) (by linarith)
    apply le_of_mul_le_mul_left _ pos
    linarith
  · rintro ⟨ha,hb,h⟩ u v hu hv
    rcases h with hc|hc
    · positivity
    have p : 0 ≤ a*u^2 + b*v^2 := by positivity
    have r : (2*c*u*v)^2 ≤ (a*u^2 + b*v^2)^2 := by
      linarith [sq_nonneg (a*u^2-b*v^2),
        mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ u^2*v^2)]
    by_contra! hh
    nlinarith

theorem cone_normalize (a b c : ℝ) :
    cone a b c ↔ ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u+v=1 →
       0 ≤ a*u^2 + 2*c*u*v + b*v^2 := by
  refine ⟨fun h u v hu hv _ => h u v hu hv,?_⟩
  intro h u v hu hv
  rcases (add_nonneg hu hv).eq_or_lt with e|e
  · have hu' : u = 0 := by linarith
    have hv' : v = 0 := by linarith
    simp [hu',hv']
  have r := h (u/(u+v)) (v/(u+v)) (div_nonneg hu e.le) (div_nonneg hv e.le)
    (by rw [← add_div,div_self e.ne'])
  field_simp at r
  linarith

/-- Independent losses of source matching on the two preparation lines
preserve the verdict if the threshold is attenuated on the same lines. -/
theorem scale_cone (a b c s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    cone (s^2*a) (t^2*b) (s*t*c) ↔ cone a b c := by
  constructor
  · intro h u v hu hv
    have r := h (u/s) (v/t) (div_nonneg hu hs.le) (div_nonneg hv ht.le)
    convert r using 1
    field_simp
  · intro h u v hu hv
    convert h (s*u) (t*v) (mul_nonneg hs.le hu) (mul_nonneg ht.le hv) using 1
    ring

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

theorem two_orbit (x y : X) {r : ℝ} (hr : 0 < r) :
    ResponseFits {x,y} r ↔ cone (‖x‖^2-r^2) (‖y‖^2-r^2) (⟪x,y⟫_ℝ-r^2) := by
  rw [response_hull_iff (by simp) hr,convexHull_pair,cone_normalize]
  have aux (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (e : u+v=1) :
      r ≤ ‖u • x + v • y‖ ↔ 0 ≤ (‖x‖^2-r^2)*u^2 +
        2*(⟪x,y⟫_ℝ-r^2)*u*v + (‖y‖^2-r^2)*v^2 := by
    rw [← sq_le_sq₀ hr.le (norm_nonneg _), norm_add_sq_real,real_inner_smul_left,
      real_inner_smul_right,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hu,abs_of_nonneg hv]
    have k : (u+v)^2*r^2 = r^2 := by rw [e]; ring
    constructor <;> intro h <;> linarith
  constructor
  · intro h u v hu hv e
    exact (aux u v hu hv e).mp (h _ ⟨u,v,hu,hv,e,rfl⟩)
  · rintro h _ ⟨u,v,hu,hv,e,rfl⟩
    exact (aux u v hu hv e).mpr (h u v hu hv e)

#print axioms cone_iff
#print axioms cone_normalize
#print axioms scale_cone
#print axioms two_orbit

end
end ActiveID
