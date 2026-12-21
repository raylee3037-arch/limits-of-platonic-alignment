import LossOnly
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace Stable
noncomputable section
open Align Platonic Set Filter Topology

theorem derivative_form {v : ℝ → ℝ} (hv : v 0 = 0) (c : ℝ) :
    slopeAtZero v c ↔ HasDerivAt v c 0 := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  constructor
  · intro h ε hp
    obtain ⟨r,p,q⟩ := h.2 ε hp
    refine Metric.eventually_nhds_iff.mpr ⟨r,p,?_⟩
    intro t ht
    rw [dist_zero_right,Real.norm_eq_abs] at ht
    simpa only [hv,sub_zero,smul_eq_mul,Real.norm_eq_abs] using q t ht
  intro h
  refine ⟨hv,fun ε hp => ?_⟩
  obtain ⟨r,p,q⟩ := Metric.eventually_nhds_iff.mp (h hp)
  refine ⟨r,p,fun s u => ?_⟩
  have v' := q (y := s) (by rwa [dist_zero_right,Real.norm_eq_abs])
  simpa only [hv,sub_zero,smul_eq_mul,Real.norm_eq_abs] using v'

variable {I S : Type} [Fintype S] {m : ℕ}
omit [Fintype S] in
theorem exact_derivative (A : Study S m) (b : (S → Vec m) → ℝ) (u : ∀ f, |b f| ≤ 1)
    (c : ℝ) : slopeAtZero (query A b) c ↔ HasDerivAt (query A b) c 0 := by
  have env : Envelope (fun p : A.D => p.val.1) (fun p : A.D => b p.val.2) (query A b) := by
    refine value_envelope (fun p => A.nn _ p.property) ?_ ⟨1,zero_lt_one,fun p => u _⟩
    intro δ h
    obtain ⟨p,hp,l⟩ := A.low δ h
    exact ⟨⟨p,hp⟩,l⟩
  exact derivative_form (envelope_zero env) c

theorem derivative_iff [Fintype I] [Nontrivial I] (A : I → Study S m) :
    Independent A ↔
    ∃ a : ℝ, 0 < a ∧ (∀ i, HasDerivAt (query (A i) reserve) a 0) ∧
      ∃ K : S → S → ℝ, ∀ s t i, HasDerivAt (query (A i) (component s t)) (K s t) 0 := by
  rw [loss_only_iff,SameSlopes]
  simp only [exact_derivative _ reserve reserve_unit,
    exact_derivative _ (component _ _) (component_unit _ _)]

end
end Stable
