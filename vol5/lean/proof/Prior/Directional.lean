import Critical

/-! Protect every unit linear readout of a representation. Averaging over
coordinates would permit a few weak directions to disappear in the mean. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
variable {S X Y : Type} [Fintype S] {p : S → ℝ} {m : ℕ}
variable {k : ℕ}

def directionalErr (p : S → ℝ) (f g : S → Vec m) (a : Vec m) :=
  ∑ s, p s * ⟪f s - g s,a⟫_ℝ^2

def DirectionOK (p : S → ℝ) (x : S → X) (y : S → Y) (m : ℕ) (t : ℝ) : Prop :=
  ∃ (f : X → Vec m) (g : Y → Vec m) (Q : Rotation m), White p (f ∘ x) ∧
    White p (g ∘ y) ∧ ∀ a : Vec m, ‖a‖ = 1 → directionalErr p (f ∘ x) (Q ∘ (g ∘ y)) a ≤ t

theorem synth_lift {x : S → X} {f : S → Vec m} {u : Fin m → view p x}
    (e : ∀ j, cols p f j = (u j).val) (a : Vec m) :
    (synth u a).val = liftCol p (fun s => ⟪f s,a⟫_ℝ) := by
  ext s
  rw [synth_apply,Submodule.coe_sum,WithLp.ofLp_sum,Finset.sum_apply]
  change ∑ i, a i * (u i).val s = √(p s) * ⟪f s,a⟫_ℝ
  rw [inner_coords,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← e]
  change a i * (√(p s) * f s i) = _
  ring

theorem dir_score (hp : ∀ s, 0 < p s) {x : S → X} {y : S → Y}
    {f g : S → Vec m} {u : Fin m → view p x} {v : Fin m → view p y}
    (hf : White p f) (hg : White p g) (eu : ∀ j, cols p f j = (u j).val)
    (ev : ∀ j, cols p g j = (v j).val) {a : Vec m} (ha : ‖a‖ = 1) :
    directionalErr p f g a = 2 - 2 * ⟪cross p x y (synth u a),synth v a⟫_ℝ := by
  rw [cross_inner,synth_lift eu,synth_lift ev,inner_lift hp]
  have hf' := project_cov hf a a
  have hg' := project_cov hg a a
  rw [real_inner_self_eq_norm_sq,ha,one_pow] at hf' hg'
  have e : directionalErr p f g a =
      (∑ s, p s * (⟪f s,a⟫_ℝ * ⟪f s,a⟫_ℝ)) + (∑ s, p s * (⟪g s,a⟫_ℝ * ⟪g s,a⟫_ℝ)) -
      2 * ∑ s, p s * (⟪f s,a⟫_ℝ * ⟪g s,a⟫_ℝ) := by
    rw [directionalErr,← sum_add_distrib,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by rw [inner_sub_left]; ring
  rw [e,hf',hg']
  ring

/-- Dimension k+1 is feasible in the worst direction exactly at the threshold
given by the singular value with zero-based index k. -/
theorem directional_iff (hp : ∀ s, 0 < p s) (x : S → X) (y : S → Y) (k : ℕ) (t : ℝ) :
    DirectionOK p x y (k+1) t ↔ k+1 ≤ finrank ℝ (view p x) ∧
      k+1 ≤ finrank ℝ (view p y) ∧ 2 - 2 * (cross p x y).singularValues k ≤ t := by
  constructor
  · rintro ⟨f,g,Q,hf,hg,h⟩
    have hq : White p ((Q ∘ g) ∘ y) := white_rotate hg Q
    obtain ⟨u,hu,eu⟩ := decode hp x hf
    obtain ⟨v,hv,ev⟩ := decode hp y hq
    obtain ⟨a,ha,e⟩ := critical_score (cross p x y) hu hv
    refine ⟨(local_dimension hp x).mp ⟨f,hf⟩,(local_dimension hp y).mp ⟨g,hg⟩,?_⟩
    have h' : directionalErr p (f ∘ x) ((Q ∘ g) ∘ y) a ≤ t := h a ha
    rw [dir_score hp hf hq eu ev ha] at h'
    linarith only [e,h']
  · rintro ⟨hx,hy,h⟩
    obtain ⟨u,v,hu,hv,eq,_⟩ := ky_attain (cross p x y) hx hy
    obtain ⟨f,hf,eu⟩ := encode hp x hu
    obtain ⟨g,hg,ev⟩ := encode hp y hv
    refine ⟨f,g,LinearIsometryEquiv.refl ℝ _,hf,hg,fun a ha => ?_⟩
    change directionalErr p (f ∘ x) (g ∘ y) a ≤ t
    rw [dir_score hp hf hg eu ev ha]
    linarith only [h,uniform_score (cross p x y) hv eq ha]

theorem both_attained (hp : ∀ s, 0 < p s) {x : S → X} {y : S → Y}
    (hx : k+1 ≤ finrank ℝ (view p x)) (hy : k+1 ≤ finrank ℝ (view p y)) :
    ∃ (f : X → Vec (k+1)) (g : Y → Vec (k+1)), White p (f ∘ x) ∧ White p (g ∘ y) ∧
      err p (f ∘ x) (g ∘ y) = pairFloor p x y (k+1) ∧
      ∀ a : Vec (k+1), ‖a‖ = 1 →
        directionalErr p (f ∘ x) (g ∘ y) a ≤ 2 - 2 * (cross p x y).singularValues k := by
  obtain ⟨u,v,hu,hv,eq,e⟩ := ky_attain (cross p x y) hx hy
  obtain ⟨f,hf,eu⟩ := encode hp x hu
  obtain ⟨g,hg,ev⟩ := encode hp y hv
  refine ⟨f,g,hf,hg,?_,fun a ha => ?_⟩
  · rw [err_eq hp hf hg]
    simp only [pairFloor,eu,ev,← cross_inner x y,e]
  · rw [dir_score hp hf hg eu ev ha]
    linarith only [uniform_score (cross p x y) hv eq ha]

end
end Approx
