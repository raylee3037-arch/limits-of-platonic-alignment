import Fixed

/-! A common world frame with simultaneous average and worst-direction
constraints. The polar choice attains both thresholds at every view. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
variable {S X : Type} [Fintype S] {p : S → ℝ} {m k : ℕ}

theorem synth_axes (a : Vec m) : synth (axes m) a = a := by
  rw [← (axes m).sum_repr' a]
  simp only [map_sum,map_smul,on_axis]

theorem target_dir_score (hp : ∀ s, 0 < p s) {x : S → X}
    {h f : S → Vec m} {v : Fin m → view p x}
    (hh : White p h) (hf : White p f) (ev : ∀ j, cols p f j = (v j).val)
    {a : Vec m} (ha : ‖a‖ = 1) :
    directionalErr p h f a =
      2 - 2 * ⟪projected p x (cols p h) a,synth v a⟫_ℝ := by
  obtain ⟨u,_,eu⟩ := decode hp id (f := h) hh
  have eu' : ∀ j, cols p h j = (u j).val := eu
  rw [dir_score hp hh hf eu' ev ha,projected_apply,synth_columns,← synth_lift eu']
  rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem polar_scores (T : Vec (k+1) →ₗ[ℝ] E) (hd : k+1 ≤ finrank ℝ E) :
    ∃ w : Fin (k+1) → E, Orthonormal ℝ w ∧
      (∑ j, ⟪T (axes _ j),w j⟫_ℝ) = ky T (k+1) ∧
      ∀ a : Vec (k+1), ‖a‖ = 1 → T.singularValues k ≤ ⟪T a,synth w a⟫_ℝ := by
  obtain ⟨u,v,hu,hv,diag,e⟩ := ky_attain T (by simp [Vec]) hd
  let w (j : Fin (k+1)) := ∑ i, ⟪axes _ j,u i⟫_ℝ • v i
  refine ⟨w,?_,?_,?_⟩
  · rw [orthonormal_iff_ite]
    intro j l
    unfold w
    rw [hv.inner_sum]
    simpa using rows_orthogonal hu j l
  · rw [← e]
    simp only [w,inner_sum,real_inner_smul_right]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    conv_rhs => rw [← (axes _).sum_repr' (u i)]
    simp only [map_sum,map_smul,sum_inner,real_inner_smul_left]
  · have g (i j : Fin (k+1)) : ⟪u i,u j⟫_ℝ = ⟪axes _ i,axes _ j⟫_ℝ := by
      rw [orthonormal_iff_ite.mp hu,orthonormal_iff_ite.mp (axes _).orthonormal]
    obtain ⟨Q,hQ⟩ := (rotation_iff_gram _ _).mpr g
    have su (a : Vec (k+1)) : synth u a = Q a := by
      rw [← (axes _).sum_repr' a]
      simp only [map_sum,map_smul,on_axis,hQ]
    have sw (j : Fin (k+1)) : w j = synth v (Q.symm (axes _ j)) := by
      rw [synth_apply]
      unfold w
      apply sum_congr rfl
      intro i _
      rw [hQ,real_inner_comm,Q.inner_map_eq_flip,real_inner_comm,axes,
        EuclideanSpace.inner_basisFun_real]
    have sw' (a : Vec (k+1)) : synth w a = synth v (Q.symm a) := by
      rw [← (axes _).sum_repr' a]
      simp only [map_sum,map_smul,on_axis,sw]
    intro a ha
    have z := uniform_score T hv diag ((Q.symm.norm_map a).trans ha)
    rw [su,Q.apply_symm_apply,← sw'] at z
    exact z

def worstFloor (p : S → ℝ) (x : S → X) (h : S → Vec (k+1)) : ℝ :=
  2 - 2 * (projected p x (cols p h)).singularValues k

theorem worst_lower (hp : ∀ s, 0 < p s) (x : S → X) {h : S → Vec (k+1)}
    (hh : White p h) {f : X → Vec (k+1)} (hf : White p (f ∘ x)) (Q : Rotation (k+1)) :
    ∃ a : Vec (k+1), ‖a‖ = 1 ∧
      worstFloor p x h ≤ directionalErr p h (Q ∘ (f ∘ x)) a := by
  have hq : White p ((Q ∘ f) ∘ x) := white_rotate hf Q
  obtain ⟨v,hv,ev⟩ := decode hp x hq
  obtain ⟨a,ha,e⟩ := critical_score (projected p x (cols p h)) (axes _).orthonormal hv
  rw [synth_axes] at e
  refine ⟨a,ha,?_⟩
  change worstFloor p x h ≤ directionalErr p h ((Q ∘ f) ∘ x) a
  rw [target_dir_score hp hh hq ev ha,worstFloor]
  linarith only [e]

theorem target_both (hp : ∀ s, 0 < p s) {x : S → X} {h : S → Vec (k+1)}
    (hh : White p h) (hd : k+1 ≤ finrank ℝ (view p x)) :
    ∃ f : X → Vec (k+1), White p (f ∘ x) ∧ err p h (f ∘ x) = targetFloor p x h ∧
      ∀ a : Vec (k+1), ‖a‖ = 1 → directionalErr p h (f ∘ x) a ≤ worstFloor p x h := by
  obtain ⟨u,hu,hs,hdir⟩ := polar_scores (projected p x (cols p h)) hd
  obtain ⟨f,hf,e⟩ := encode hp x hu
  refine ⟨f,hf,?_,fun a ha => ?_⟩
  · rw [err_eq hp hh hf,targetFloor,support,← hs]
    simp only [e,projected_inner]
  · rw [target_dir_score hp hh hf e ha,worstFloor]
    linarith only [hdir a ha]

/-- A single world target suffices for every view and every readout.
b is a total squared budget while t controls each unit direction. -/
theorem star_both_iff {I : Type} {V : I → Type}
    (hp : ∀ s, 0 < p s) (v : ∀ i, S → V i) (k : ℕ) (b t : I → ℝ) :
    (∃ h : S → Vec (k+1), White p h ∧ ∀ i, ∃ (f : V i → Vec (k+1)) (Q : Rotation (k+1)),
      White p (f ∘ v i) ∧ err p h (Q ∘ (f ∘ v i)) ≤ b i ∧
      ∀ a : Vec (k+1), ‖a‖ = 1 → directionalErr p h (Q ∘ (f ∘ v i)) a ≤ t i) ↔
    Fits p v (k+1) ∧ ∃ h : S → Vec (k+1), White p h ∧
      ∀ i, targetFloor p (v i) h ≤ b i ∧ worstFloor p (v i) h ≤ t i := by
  constructor
  · rintro ⟨h,hh,H⟩
    refine ⟨fun i => ?_,h,hh,fun i => ?_⟩
    · obtain ⟨f,_,hf,_⟩ := H i
      exact (local_dimension hp (v i)).mp ⟨f,hf⟩
    · obtain ⟨f,Q,hf,hb,ht⟩ := H i
      obtain ⟨a,ha,e⟩ := worst_lower hp (v i) hh hf Q
      exact ⟨(target_lower hp (v i) hh hf Q).trans hb,e.trans (ht a ha)⟩
  · rintro ⟨hd,h,hh,H⟩
    refine ⟨h,hh,fun i => ?_⟩
    obtain ⟨f,hf,e,u⟩ := target_both hp hh (hd i)
    exact ⟨f,LinearIsometryEquiv.refl ℝ _,hf,e.le.trans (H i).1,
      fun a ha => (u a ha).trans (H i).2⟩

end
end Approx
