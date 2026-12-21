import Tilt

/-! Exact finite-dimensional, two-relation population theorem. The same
strict criterion handles signed identity training and squared prediction. -/
namespace Relations
noncomputable section
open Finset
open scoped InnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ}

theorem away_sphere (v : Frame F m) [FiniteDimensional ℝ F] :
    IsCompact {x | ‖x‖=1 ∧ Away v x} := by
  have c : IsClosed {x | Away v x} := by
    rw [show {x | Away v x} = ⋂ j, {x | ⟪v j,x⟫_ℝ=0} by ext x;simp [Away]]
    exact isClosed_iInter fun j => isClosed_eq (continuous_const.inner continuous_id)
      continuous_const
  have h := (isCompact_sphere (0:F) 1).inter_right c
  rw [show {x | ‖x‖=1 ∧ Away v x} = Metric.sphere (0:F) 1 ∩ {x | Away v x} by
    ext x;simp]
  exact h

theorem normalized {u : Frame E m} {x : E} (h : 0 < ‖x‖) (e : Away u x) :
    ‖‖x‖⁻¹ • x‖=1 ∧ Away u (‖x‖⁻¹ • x) := by
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']
  · intro j;rw [real_inner_smul_right,e j,mul_zero]

theorem cap_reaches (v : Frame F m) (K : F →ₗ[ℝ] E) [FiniteDimensional ℝ F] :
    ∃ r, 0≤r ∧ Ceiling K v r ∧
      (r=0 ∨ ∃ y, ‖y‖=1 ∧ Away v y ∧ ‖K y‖=r) := by
  by_cases h : Set.Nonempty {x | ‖x‖=1 ∧ Away v x}
  · obtain ⟨y,hy,high⟩ := (away_sphere v).exists_isMaxOn h
      K.continuous_of_finiteDimensional.norm.continuousOn
    refine ⟨‖K y‖,norm_nonneg _,?_,Or.inr ⟨y,hy.1,hy.2,rfl⟩⟩
    intro x e
    by_cases hx : x=0
    · simp [hx]
    have pos := norm_pos_iff.mpr hx
    have b : ‖K (‖x‖⁻¹ • x)‖ ≤ ‖K y‖ := high (normalized pos e)
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_eq_div] at b
    exact (div_le_iff₀ pos).mp b
  · refine ⟨0,le_rfl,?_,Or.inl rfl⟩
    intro y e
    have z : y=0 := by
      by_contra h'
      exact h ⟨_,normalized (norm_pos_iff.mpr h') e⟩
    simp [z]

variable {p : Game E F m}
theorem one_cap [FiniteDimensional ℝ F] (q : NoRival p) :
    ∃ r, 0≤r ∧ Ceiling p.K p.v r ∧ ∀ i, p.b*r < strength p i := by
  obtain ⟨r,hr,cap,e⟩ := cap_reaches p.v p.K
  refine ⟨r,hr,cap,fun i => ?_⟩
  rcases hr.eq_or_lt with h|h
  · rw [← h,mul_zero]
    exact strength_pos _ _
  obtain ⟨y,hy,ay,eq⟩ := e.resolve_left h.ne'
  have cl:=both_clean q
  have keto : Away p.u (p.K y) := by
    intro j
    rw [p.dual,cl.right,real_inner_smul_left,ay j,mul_zero]
  have d := normalized (eq.symm ▸ h : 0 < ‖p.K y‖) keto
  have b := off_rival q i d.1 hy d.2 ay
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,eq,pow_two,← mul_assoc r⁻¹ r r,
    inv_mul_cancel₀ h.ne',one_mul] at b
  exact b

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem necessary_strict (q : NoRival p) : ∃ r, Strict p r := by
  obtain ⟨r,hr,cap,h⟩ := one_cap q
  obtain ⟨t,ht,rev,k⟩ := one_cap (reverse_rival q)
  refine ⟨max r t, both_clean q,positive_necessary q,hr.trans (le_max_left _ _),?_,?_,?_⟩
  · exact fun y e => (cap y e).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg y))
  · exact fun x e => (rev x e).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x))
  · intro i
    rcases le_total r t with a|a
    · rw [max_eq_right a]; exact k i
    · rw [max_eq_left a]; exact h i

theorem same_object_identity (p : Game E F m) :
    Universal p (RawFit p) ↔ ∃ r, Strict p r := by
  exact ⟨fun e => necessary_strict (no_raw_rival e),fun ⟨_,z⟩ =>
    universal_of_anchored (raw_solution z)⟩

theorem same_object_prediction {h : Head E F m}
    (rich : DiagonalOK h) (closed : WholeHead p h) :
    Universal p (Fit p h) ↔ ∃ r, Strict p r := by
  exact ⟨fun e => necessary_strict (no_pred_rival rich closed e),fun ⟨_,z⟩ =>
    universal_of_anchored (prediction_solution z rich)⟩

theorem same_object_linear (p : Game E F m) :
    Universal p (Fit p LinearHead) ↔ ∃ r, Strict p r :=
  same_object_prediction diagonal_linear (whole_linear p)

end
end Relations
