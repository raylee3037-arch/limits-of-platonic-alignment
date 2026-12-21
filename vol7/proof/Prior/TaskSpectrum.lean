import Band
import Fixed

/-! A prescribed leading world eigenspace. In the symmetric hard-whitened
squared-error objective, the excess is twice the deficit of this trace.
All statements are about population feasibility or optimal values. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n m : ℕ}

theorem restricted_lower (B : Band E n m) (U : Submodule ℝ E) {u : Fin m → U}
    (hu : Orthonormal ℝ u) :
    2 * (B.inside - B.outside) * (m - visible U (ideal B)) ≤
      excess B (fun j => (u j).val) := by
  have e := selected_energy B (hu.comp_linearIsometry U.subtypeₗᵢ)
  exact le_trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (coverage_upper U (ideal B) hu) _)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr B.gap))) e.1

theorem restricted_upper (B : Band E n m) (U : Submodule ℝ E) (hd : m ≤ finrank ℝ U) :
    ∃ u : Fin m → U, Orthonormal ℝ u ∧
      excess B (fun j => (u j).val) ≤ 2 * (B.top - B.bottom) * (m - visible U (ideal B)) := by
  obtain ⟨u,hu,he⟩ := coverage_attain U (ideal B) hd
  refine ⟨u,hu,?_⟩
  rw [← he]
  exact (selected_energy B (hu.comp_linearIsometry U.subtypeₗᵢ)).2

variable {S X : Type} [Fintype S] {p : S → ℝ}

theorem covariance_norm (p : S → ℝ) (f g : S → Vec m) (a : Vec m) :
    ‖covarianceMap p f g a‖^2 = ∑ j, ⟪synth (cols p f) a, cols p g j⟫_ℝ^2 := by
  rw [← real_inner_self_eq_norm_sq,inner_coords]
  apply sum_congr rfl
  intro j _
  rw [← EuclideanSpace.inner_basisFun_real _ _ j,covarianceMap,LinearMap.comp_apply,
    LinearMap.adjoint_inner_left]
  change ⟪_,synth (cols p g) (axes m j)⟫_ℝ * _ = _
  rw [on_axis,sq]

theorem covariance_contract (hp : ∀ s, 0 < p s) {f g : S → Vec m}
    (hf : White p f) (hg : White p g) (a : Vec m) :
    ‖covarianceMap p f g a‖ ≤ ‖a‖ := by
  have he := bessel ((white_cols hp).mp hg).1 (synth (cols p f) a)
  rw [synth_norm ((white_cols hp).mp hf).1] at he
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [covariance_norm]
  exact (sum_le_sum fun j _ => by rw [real_inner_comm (cols p g j)]).trans he

theorem covariance_overlap (p : S → ℝ) (f g : S → Vec m) :
    powerSum (covarianceMap p f g) m = overlap (cols p f) (cols p g) := by
  rw [← full_power _ (axes m) (by simp)]
  simp only [covariance_norm,on_axis,overlap]

theorem procrustes_overlap (hp : ∀ s, 0 < p s) {f g : S → Vec m} (hf : White p f)
    (hg : White p g) : fixedFloor p f g ≤ 2 * (m - overlap (cols p f) (cols p g)) := by
  have ht := power_le_ky (covarianceMap p f g) (covariance_contract hp hf hg) m
  rw [covariance_overlap] at ht
  rw [fixedFloor,col_energy hf,col_energy hg]
  linarith only [ht]

theorem task_rotation (hp : ∀ s, 0 < p s) {h f : S → Vec m} (hh : White p h) (hf : White p f)
    {B : Band (Space S) n m} (e : ideal B = cols p h) :
    (B.inside - B.outside) * fixedFloor p h f ≤ excess B (cols p f) := by
  have ht := (selected_energy B ((white_cols hp).mp hf).1).1
  rw [e] at ht
  have hs := mul_le_mul_of_nonneg_left (procrustes_overlap hp hh hf) (sub_nonneg.mpr B.gap)
  linarith only [ht,hs]

theorem task_view (hp : ∀ s, 0 < p s) {h : S → Vec m} (hh : White p h)
    {B : Band (Space S) n m} (e : ideal B = cols p h)
    {x : S → X} (hd : m ≤ finrank ℝ (view p x)) :
    (∀ f : X → Vec m, White p (f ∘ x) →
      (B.inside - B.outside) * targetFloor p x h ≤ excess B (cols p (f ∘ x))) ∧
    ∃ f : X → Vec m, White p (f ∘ x) ∧
      excess B (cols p (f ∘ x)) ≤ 2 * (B.top - B.bottom) * targetFloor p x h := by
  have lo : (m : ℝ) - visible (view p x) (ideal B) ≤ targetFloor p x h := by
    rw [e]
    exact (anchor_window hp x hh).1
  have hi : targetFloor p x h ≤ 2 * (m - visible (view p x) (ideal B)) := by
    rw [e]
    exact (anchor_window hp x hh).2
  constructor
  · intro f hf
    obtain ⟨u,hu,eq⟩ := decode hp x hf
    rw [funext eq]
    refine le_trans ?_ (restricted_lower B _ hu)
    linarith only [mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr B.gap)]
  · obtain ⟨u,hu,he⟩ := restricted_upper B _ hd
    obtain ⟨f,hf,eq⟩ := encode hp x hu
    refine ⟨f,hf,?_⟩
    rw [funext eq]
    exact he.trans (mul_le_mul_of_nonneg_left lo
      (mul_nonneg (by norm_num) (sub_nonneg.mpr B.range_ok)))

end
end Approx
