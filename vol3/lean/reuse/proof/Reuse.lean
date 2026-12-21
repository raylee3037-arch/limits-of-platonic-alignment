import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A decision criterion for one shared scalar readout with environment-wise
positive normalization. The coefficient is eliminated, even for rank-deficient
evaluation maps and at the endpoint of a closed error budget. -/
namespace StableViews
noncomputable section
open Finset InnerProductSpace
open scoped InnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def unitOut (v : F) : F := ‖v‖⁻¹ • v

theorem unitOut_norm {v : F} (hv : v ≠ 0) : ‖unitOut v‖ = 1 := by
  rw [unitOut, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)

theorem unitOut_error {v h : F} (hv : v ≠ 0) (hh : ‖h‖ = 1) (ε : ℝ) :
    ‖unitOut v - h‖ ^ 2 ≤ ε ↔ (1 - ε / 2) * ‖v‖ ≤ ⟪v,h⟫_ℝ := by
  rw [norm_sub_sq_real, unitOut_norm hv, hh, unitOut, real_inner_smul_left,
      inv_mul_eq_div]
  have eq : 1 - ε / 2 ≤ ⟪v,h⟫_ℝ / ‖v‖ ↔ _ :=
    le_div_iff₀ (norm_pos_iff.mpr hv)
  rw [← eq]
  constructor <;> intro q <;> linarith

theorem inner_at_unit {v : F} (hv : v ≠ 0) : ⟪v,unitOut v⟫_ℝ = ‖v‖ := by
  rw [unitOut, real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), one_mul]

theorem nonnegative_slope {a b : ℝ} (ha : 0 < a)
    (h : ∀ t : ℝ, 0 ≤ t → 0 < a + t * b) : 0 ≤ b := by
  by_contra! hb
  have ht := h (a / (-b)) (div_pos ha (neg_pos.mpr hb)).le
  have H := div_mul_cancel₀ a (ne_of_gt (neg_pos.mpr hb))
  rw [mul_neg] at H
  linarith

variable {ι : Type} [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def rays (X : ι → E →ₗ[ℝ] F) (h : ι → F) (c : ℝ) : Set E :=
  {v | ∃ (e : ι) (u : F) (t : ℝ), ‖u‖ ≤ 1 ∧ 0 ≤ t ∧
    v = (X e).adjoint (h e) + t • (X e).adjoint (h e - c • u)}

def clear (X : ι → E →ₗ[ℝ] F) (h : ι → F) (c : ℝ) : Prop :=
  (0 : E) ∉ closure (convexHull ℝ (rays X h c))

variable [Fintype ι] [Nonempty ι]

theorem ray_alternative (X : ι → E →ₗ[ℝ] F) (h : ι → F) {c : ℝ} (hc : 0 < c) :
    (∃ a : E, ∀ e, X e a ≠ 0 ∧ c * ‖X e a‖ ≤ ⟪X e a,h e⟫_ℝ) ↔ clear X h c := by
  classical
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨i,_,hi⟩ := univ.exists_min_image (fun e => ⟪X e a,h e⟫_ℝ) univ_nonempty
    let f := toDual ℝ E a
    let r := ⟪X i a,h i⟫_ℝ
    have hr : 0 < r := lt_of_lt_of_le (mul_pos hc (norm_pos_iff.mpr (ha i).1)) (ha i).2
    have sub : rays X h c ⊆ {y | r ≤ f y} := by
      rintro _ ⟨e,u,t,hu,ht,rfl⟩
      change r ≤ ⟪a,_⟫_ℝ
      rw [inner_add_right, real_inner_smul_right, LinearMap.adjoint_inner_right,
        LinearMap.adjoint_inner_right, inner_sub_right, real_inner_smul_right]
      have bound : ⟪X e a,u⟫_ℝ ≤ ‖X e a‖ := by
        calc
          _ ≤ ‖X e a‖ * ‖u‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
          _ ≤ ‖X e a‖ * 1 := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
          _ = _ := mul_one _
      exact le_add_of_le_of_nonneg (hi e (mem_univ _)) (mul_nonneg ht
        (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left bound hc.le).trans (ha e).2)))
    have inc := closure_minimal (convexHull_min sub (convex_halfSpace_ge f.isLinear r))
      (isClosed_le continuous_const f.continuous)
    intro hz
    have H : r ≤ f 0 := inc hz
    rw [map_zero] at H
    exact hr.not_ge H
  · intro hz
    obtain ⟨f,r,hr,hf⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ (rays X h c)).closure isClosed_closure hz
    rw [map_zero] at hr
    let a := (toDual ℝ E).symm f
    refine ⟨a,fun e => ?_⟩
    have pos : ∀ u : F, ‖u‖ ≤ 1 → ∀ t : ℝ, 0 ≤ t →
        0 < ⟪X e a,h e⟫_ℝ + t * (⟪X e a,h e⟫_ℝ - c * ⟪X e a,u⟫_ℝ) := by
      intro u hu t ht
      let b := (X e).adjoint (h e) + t • (X e).adjoint (h e - c • u)
      have hb : b ∈ rays X h c := ⟨e,u,t,hu,ht,rfl⟩
      have H : 0 < ⟪a,b⟫_ℝ := by
        rw [show ⟪a,b⟫_ℝ = f b from toDual_symm_apply]
        exact hr.trans (hf b (subset_closure (subset_convexHull ℝ _ hb)))
      unfold b at H
      rw [inner_add_right, real_inner_smul_right, LinearMap.adjoint_inner_right,
        LinearMap.adjoint_inner_right, inner_sub_right, real_inner_smul_right] at H
      exact H
    have ha : 0 < ⟪X e a,h e⟫_ℝ := by
      simpa using pos 0 (by simp) 0 le_rfl
    have hx : X e a ≠ 0 := by
      intro he
      simp [he] at ha
    have H := nonnegative_slope ha (pos _ (unitOut_norm hx).le)
    rw [inner_at_unit hx] at H
    exact ⟨hx, sub_nonneg.mp H⟩

theorem shared_scalar_iff (X : ι → E →ₗ[ℝ] F) (h : ι → F)
    (hh : ∀ e, ‖h e‖ = 1) {ε : ℝ} (hε : ε < 2) :
    (∃ a : E, ∀ e, X e a ≠ 0 ∧ ‖unitOut (X e a) - h e‖ ^ 2 ≤ ε) ↔
    clear X h (1 - ε / 2) := by
  rw [← ray_alternative X h (show 0 < 1 - ε / 2 by linarith)]
  exact exists_congr fun _ => forall_congr' fun e => and_congr_right fun hn =>
    unitOut_error hn (hh e) ε

theorem common_target_iff (X : ι → E →ₗ[ℝ] F) (h : ι → F)
    (hh : ∀ e, ‖h e‖ = 1) :
    (∃ a : E, ∀ e, X e a ≠ 0 ∧ unitOut (X e a) = h e) ↔ clear X h 1 := by
  have ht := shared_scalar_iff X h hh (show (0 : ℝ) < 2 by norm_num)
  simpa [sq_nonpos_iff, sub_eq_zero] using ht

variable {I B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [FiniteDimensional ℝ B]

/-- Simultaneous scalar alignment, including a shared formula for the target.
The right side quantifies only over unit targets and uses observable closed sets. -/
theorem shared_system_iff (X : I → ι → E →ₗ[ℝ] F) (Y : ι → B →ₗ[ℝ] F)
    {ε : ℝ} (hε : ε < 2) :
    (∃ (a : I → E) (b : B), (∀ e, Y e b ≠ 0) ∧ ∀ i e,
      X i e (a i) ≠ 0 ∧ ‖unitOut (X i e (a i)) - unitOut (Y e b)‖ ^ 2 ≤ ε) ↔
    (∃ h : ι → F, (∀ e, ‖h e‖ = 1) ∧ clear Y h 1 ∧
      ∀ i, clear (X i) h (1 - ε / 2)) := by
  classical
  constructor
  · rintro ⟨a,b,hb,ha⟩
    let h := fun e => unitOut (Y e b)
    have hw : ∀ e, ‖h e‖ = 1 := fun e => unitOut_norm (hb e)
    refine ⟨h,hw,(common_target_iff Y h hw).mp ⟨b,fun e => ⟨hb e,rfl⟩⟩,fun i => ?_⟩
    exact (shared_scalar_iff (X i) h hw hε).mp ⟨a i,ha i⟩
  rintro ⟨h,hw,hy,hx⟩
  obtain ⟨b,hb⟩ := (common_target_iff Y h hw).mpr hy
  have H := fun i => (shared_scalar_iff (X i) h hw hε).mpr (hx i)
  refine ⟨fun i => (H i).choose,b,fun e => (hb e).1,fun i e => ?_⟩
  rw [(hb e).2]
  exact (H i).choose_spec e

end
end StableViews

#print axioms StableViews.unitOut_norm
#print axioms StableViews.unitOut_error
#print axioms StableViews.inner_at_unit
#print axioms StableViews.nonnegative_slope
#print axioms StableViews.ray_alternative
#print axioms StableViews.shared_scalar_iff
#print axioms StableViews.common_target_iff
#print axioms StableViews.shared_system_iff
