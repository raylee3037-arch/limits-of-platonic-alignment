import Rigid
import Mathlib.MeasureTheory.Measure.Prod

/-! A sufficient obstruction for non-discrete observations. The direction
of absolute continuity matters: every joint null event must be product-null.
Topological support alone would not justify this step. -/
namespace Align
noncomputable section
open MeasureTheory
open scoped ENNReal
variable {X Y H : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {P : Measure (X × Y)}

/-- A common value on a law dominating a product is constant on that product.
The value space is arbitrary and no finiteness of the sample space is required. -/
theorem product_constant (hd : μ.prod ν ≪ P) {f : X → H} {g : Y → H}
    (he : ∀ᵐ z ∂P, f z.1 = g z.2) :
    ∃ c : H, (∀ᵐ x ∂μ, f x = c) ∧ ∀ᵐ y ∂ν, g y = c := by
  have h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, f x = g y :=
    Measure.ae_ae_of_ae_prod (p := fun z => f z.1 = g z.2) (hd.ae_le he)
  obtain ⟨a,ha⟩ := h.exists
  refine ⟨f a,h.mono ?_,ha.mono (fun _ e => e.symm)⟩
  intro x hx
  obtain ⟨y,hy,hz⟩ := (hx.and ha).exists
  exact hy.trans hz.symm

theorem rotation_constant {m : ℕ} (hd : μ.prod ν ≪ P) {f : X → Vec m} {g : Y → Vec m}
    (Q : Rotation m) (he : ∀ᵐ z ∂P, f z.1 = Q (g z.2)) :
    ∃ c : Vec m, (∀ᵐ x ∂μ, f x = c) ∧ ∀ᵐ y ∂ν, g y = Q.symm c := by
  obtain ⟨c,hf,hg⟩ := product_constant (f := f) (g := fun y => Q (g y)) hd he
  exact ⟨c,hf,hg.mono (fun _ e => Q.eq_symm_apply.mpr e)⟩

/-- For a mixture, R is the remaining (possibly sub-probability) measure.
Use the original marginals as μ and ν to model independent replacement. -/
theorem replacement_constant {m : ℕ} (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (R : Measure (X × Y)) {a : ℝ≥0∞}
    (ha : a ≠ 0) {f : X → Vec m} {g : Y → Vec m} (Q : Rotation m)
    (he : ∀ᵐ z ∂(R + a • μ.prod ν), f z.1 = Q (g z.2)) :
    ∃ c : Vec m, (∀ᵐ x ∂μ, f x = c) ∧ ∀ᵐ y ∂ν, g y = Q.symm c := by
  have hd : μ.prod ν ≪ R + a • μ.prod ν :=
    (Measure.absolutelyContinuous_smul ha).trans (Measure.absolutelyContinuous_of_le
      (le_add_of_nonneg_left (show (0 : Measure (X × Y)) ≤ R from bot_le)))
  exact rotation_constant hd Q he

end
end Align
