import TaskSpectrum
import Mathlib.Tactic.FieldSimp

/-! The population identity for the positive-pair objective. The band acts
as the normalized kernel on the centered space. Its action on the excluded
constant direction is immaterial to a centered representation. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
variable {S X : Type} [Fintype S] {p : S → ℝ} {n m : ℕ}

structure PositivePairs (p : S → ℝ) (π : S → S → ℝ) : Prop where
  nn : ∀ s t, 0 ≤ π s t
  sym : ∀ s t, π s t = π t s
  marginal : ∀ s, ∑ t, π s t = p s

def positiveCost (π : S → S → ℝ) (f : S → Vec m) :=
  ∑ s, ∑ t, π s t * ‖f s - f t‖^2

def acts (p : S → ℝ) (π : S → S → ℝ) (B : Band (Space S) n m) : Prop :=
  ∀ z ∈ centered p, ∀ s, B.op z s = ∑ t, π s t * z t / (√(p s) * √(p t))

variable {π : S → S → ℝ} {B : Band (Space S) n m}

theorem positive_trace (hp : ∀ s, 0 < p s) (ha : acts p π B)
    {f : S → Vec m} (hf : White p f) :
    ∑ j, ⟪B.op (cols p f j), cols p f j⟫_ℝ = ∑ s, ∑ t, π s t * ⟪f s,f t⟫_ℝ := by
  have e (j : Fin m) : ⟪B.op (cols p f j),cols p f j⟫_ℝ =
      ∑ s, ∑ t, π s t * (f s j * f t j) := by
    rw [inner_coords]
    apply sum_congr rfl
    intro s _
    rw [ha _ (((white_cols hp).mp hf).2 j),sum_mul]
    apply sum_congr rfl
    intro t _
    change π s t * (√(p t) * f t j) / _ * (√(p s) * f s j) = _
    have h₁ := (Real.sqrt_pos.mpr (hp s)).ne'
    have h₂ := (Real.sqrt_pos.mpr (hp t)).ne'
    field_simp
  simp only [e,inner_coords (f _) (f _),mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem positive_cost_eq (hp : ∀ s, 0 < p s) (hπ : PositivePairs p π) (ha : acts p π B)
    {f : S → Vec m} (hf : White p f) :
    positiveCost π f = 2*m - 2 * ∑ j, ⟪B.op (cols p f j),cols p f j⟫_ℝ := by
  have e : ∑ s, ∑ t, π s t * ‖f s‖^2 = m := by
    simp only [← sum_mul,hπ.marginal,col_energy hf]
  have g : ∑ s, ∑ t, π s t * ‖f t‖^2 = m := by
    rw [sum_comm]
    exact Eq.trans (sum_congr rfl fun _ _ => sum_congr rfl fun s _ => by rw [hπ.sym s]) e
  rw [positive_trace hp ha hf]
  unfold positiveCost
  simp only [norm_sub_sq_real,mul_add,mul_sub,mul_left_comm (π _ _) 2,sum_sub_distrib,
    sum_add_distrib,← mul_sum,e,g]
  ring

theorem ideal_score (B : Band (Space S) n m) :
    ∑ j, ⟪B.op (ideal B j),ideal B j⟫_ℝ = ∑ i ∈ univ.image B.take, B.eigen i := by
  rw [sum_image B.take.injective.injOn]
  simp only [ideal,Function.comp_apply,B.diagonal,real_inner_smul_left,real_inner_self_eq_norm_sq,
    B.basis.orthonormal.norm_eq_one,one_pow,mul_one]

theorem positive_excess (hp : ∀ s, 0 < p s) (hπ : PositivePairs p π) (ha : acts p π B)
    {h f : S → Vec m} (hh : White p h) (he : ideal B = cols p h) (hf : White p f) :
    positiveCost π f - positiveCost π h = excess B (cols p f) := by
  rw [positive_cost_eq hp hπ ha hf,positive_cost_eq hp hπ ha hh,← he,ideal_score,excess]
  ring

theorem positive_view (hp : ∀ s, 0 < p s) (hπ : PositivePairs p π) (ha : acts p π B)
    {h : S → Vec m} (hh : White p h) (he : ideal B = cols p h)
    {x : S → X} (hd : m ≤ finrank ℝ (view p x)) :
    (∀ f : X → Vec m, White p (f ∘ x) →
      (B.inside - B.outside) * targetFloor p x h ≤
        positiveCost π (f ∘ x) - positiveCost π h) ∧
    ∃ f : X → Vec m, White p (f ∘ x) ∧
      positiveCost π (f ∘ x) - positiveCost π h ≤
        2 * (B.top - B.bottom) * targetFloor p x h := by
  obtain ⟨l,u⟩ := task_view hp hh he hd
  constructor
  · intro f hf
    rw [positive_excess hp hπ ha hh he hf]
    exact l f hf
  · obtain ⟨f,hf,e⟩ := u
    exact ⟨f,hf,(positive_excess hp hπ ha hh he hf).le.trans e⟩

theorem optimum_rotation (hp : ∀ s, 0 < p s) (hπ : PositivePairs p π) (ha : acts p π B)
    {h : S → Vec m} (hh : White p h) (he : ideal B = cols p h)
    {x : S → X} {f : X → Vec m} (hf : White p (f ∘ x))
    (opt : ∀ g : X → Vec m, White p (g ∘ x) → positiveCost π (f ∘ x) ≤ positiveCost π (g ∘ x)) :
    (B.inside - B.outside) * fixedFloor p h (f ∘ x) ≤
      2 * (B.top - B.bottom) * targetFloor p x h := by
  obtain ⟨g,hg,e⟩ := (positive_view hp hπ ha hh he
    ((local_dimension hp x).mp ⟨f,hf⟩)).2
  have hs := task_rotation hp hh hf he
  rw [← positive_excess hp hπ ha hh he hf] at hs
  exact hs.trans ((sub_le_sub_right (opt g hg) _).trans e)

end
end Approx
