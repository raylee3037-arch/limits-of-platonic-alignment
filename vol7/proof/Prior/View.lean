import Worlds
import KyFan

/-! Realizing orthonormal frames by local deterministic functions.
Masses are assigned to events. The event space can have coincident observations. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
open Function
variable {S X Y : Type} [Fintype S] {p : S → ℝ} {m : ℕ}

abbrev Space (S : Type) := EuclideanSpace ℝ S

def cols (p : S → ℝ) (f : S → Vec m) (j : Fin m) : Space S :=
  liftCol p (fun s => f s j)

def err (p : S → ℝ) (f g : S → Vec m) : ℝ :=
  ∑ s, p s * ‖f s - g s‖^2

def view (p : S → ℝ) (x : S → X) : Submodule ℝ (Space S) where
  carrier := {z | z ∈ centered p ∧ FactorsThrough (fun s => z s / √(p s)) x}
  zero_mem' := ⟨(centered p).zero_mem,fun _ _ _ => by simp⟩
  add_mem' := by
    rintro a b ⟨ha,ea⟩ ⟨hb,eb⟩
    refine ⟨(centered p).add_mem ha hb,fun s t e => ?_⟩
    change (a s + b s) / _ = (a t + b t) / _
    rw [add_div,add_div]
    exact congrArg₂ (· + ·) (ea e) (eb e)
  smul_mem' := by
    rintro k a ⟨ha,ea⟩
    refine ⟨(centered p).smul_mem k ha,fun s t e => ?_⟩
    change k * a s / _ = k * a t / _
    rw [mul_div_assoc,mul_div_assoc]
    exact congrArg (k * ·) (ea e)

omit [Fintype S] in
theorem read_col (hp : ∀ s, 0 < p s) (f : S → Vec m) (j : Fin m) (s : S) :
    cols p f j s / √(p s) = f s j := by
  exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hp s)).ne'

theorem white_cols (hp : ∀ s, 0 < p s) {f : S → Vec m} :
    White p f ↔ Orthonormal ℝ (cols p f) ∧ ∀ j, cols p f j ∈ centered p := by
  simp only [White,cols,orthonormal_iff_ite,inner_lift hp,lift_center hp,and_comm]

theorem local_cols (hp : ∀ s, 0 < p s) {x : S → X} {f : S → Vec m} :
    White p f ∧ FactorsThrough f x ↔
      Orthonormal ℝ (cols p f) ∧ ∀ j, cols p f j ∈ view p x := by
  rw [white_cols hp]
  constructor
  · rintro ⟨⟨ho,hc⟩,hx⟩
    refine ⟨ho,fun j => ⟨hc j,fun s t e => ?_⟩⟩
    dsimp only
    rw [read_col hp,read_col hp,hx e]
  · rintro ⟨ho,hv⟩
    refine ⟨⟨ho,fun j => (hv j).1⟩,fun s t e => ?_⟩
    ext j
    rw [← read_col hp f j s,← read_col hp f j t]
    exact (hv j).2 e

theorem encode (hp : ∀ s, 0 < p s) (x : S → X) {u : Fin m → view p x}
    (hu : Orthonormal ℝ u) :
    ∃ f : X → Vec m, White p (f ∘ x) ∧ ∀ j, cols p (f ∘ x) j = (u j).val := by
  let f (s : S) := WithLp.toLp 2 (fun j => (u j).val s / √(p s))
  have hc (j : Fin m) : cols p f j = (u j).val := by
    ext s
    exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hp s)).ne'
  have h : White p f ∧ FactorsThrough f x := by
    rw [local_cols hp]
    rw [funext hc]
    exact ⟨hu.comp_linearIsometry (view p x).subtypeₗᵢ,fun j => (u j).property⟩
  obtain ⟨g,hg⟩ := (factorsThrough_iff _).mp h.2
  exact ⟨g,hg ▸ h.1,hg ▸ hc⟩

theorem decode (hp : ∀ s, 0 < p s) (x : S → X) {f : X → Vec m} (hf : White p (f ∘ x)) :
    ∃ u : Fin m → view p x, Orthonormal ℝ u ∧ ∀ j, cols p (f ∘ x) j = (u j).val := by
  obtain ⟨ho,hv⟩ := (local_cols hp (x := x)).mp ⟨hf,fun _ _ e => congrArg f e⟩
  exact ⟨fun j => ⟨_,hv j⟩,((view p x).subtypeₗᵢ.orthonormal_comp_iff).mp ho,fun _ => rfl⟩

theorem local_dimension (hp : ∀ s, 0 < p s) (x : S → X) :
    (∃ f : X → Vec m, White p (f ∘ x)) ↔ m ≤ finrank ℝ (view p x) := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨_,hu,_⟩ := decode hp x hf
    simpa using hu.linearIndependent.fintype_card_le_finrank
  · intro hm
    let e := Fin.castLEEmb hm
    obtain ⟨f,hf,_⟩ := encode hp x ((stdOrthonormalBasis ℝ (view p x)).orthonormal.comp e
      e.injective)
    exact ⟨f,hf⟩

theorem dim_view [Nonempty S] [Fintype X] (hp : ∀ s, 0 < p s)
    {x : S → X} (hx : Surjective x) : finrank ℝ (view p x) + 1 = Fintype.card X := by
  have : Nonempty X := Nonempty.map x ‹Nonempty S›
  have h (k : ℕ) : k ≤ finrank ℝ (view p x) ↔ k + 1 ≤ Fintype.card X := by
    rw [← local_dimension hp, ← white_iff (mass_pos hp hx)]
    exact exists_congr fun _ => white_comp _ _ _
  have hc : 0 < Fintype.card X := Fintype.card_pos
  have := (h (Fintype.card X - 1)).mpr (by omega)
  exact le_antisymm ((h _).mp le_rfl) (by omega)

theorem col_energy {f : S → Vec m} (hf : White p f) :
    ∑ s, p s * ‖f s‖^2 = (m : ℝ) := by
  simp only [← real_inner_self_eq_norm_sq,inner_coords,mul_sum]
  rw [sum_comm]
  simp [hf.2]

theorem err_eq (hp : ∀ s, 0 < p s) {f g : S → Vec m} (hf : White p f) (hg : White p g) :
    err p f g = 2 * m - 2 * ∑ j, ⟪cols p f j, cols p g j⟫_ℝ := by
  have c : ∑ s, p s * ⟪f s,g s⟫_ℝ = ∑ j, ⟪cols p f j, cols p g j⟫_ℝ := by
    simp only [inner_coords (f _) (g _),mul_sum,cols,inner_lift hp]
    rw [sum_comm]
  unfold err
  simp only [norm_sub_sq_real,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    mul_left_comm (p _) 2,← mul_sum,col_energy hf,col_energy hg,c]
  ring

theorem project_mean {f : S → Vec m} (hf : White p f) (z : Vec m) :
    ∑ s, p s * ⟪f s,z⟫_ℝ = 0 := by
  simp only [inner_coords,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp [← sum_mul,hf.1]

theorem project_cov {f : S → Vec m} (hf : White p f) (z w : Vec m) :
    ∑ s, p s * (⟪f s,z⟫_ℝ * ⟪f s,w⟫_ℝ) = ⟪z,w⟫_ℝ := by
  simp only [inner_coords,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  calc
    _ = ∑ j, (∑ s, p s * (f s i * f s j)) * (z j * w i) := by
      apply sum_congr rfl
      intro j _
      rw [sum_mul]
      exact sum_congr rfl fun s _ => by ring
    _ = _ := by simp [hf.2]

theorem white_rotate {f : S → Vec m} (hf : White p f) (Q : Rotation m) :
    White p (Q ∘ f) := by
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  have hz (i : Fin m) (s : S) : (Q ∘ f) s i = ⟪f s,Q.symm (e i)⟫_ℝ := by
    rw [← Q.inner_map_eq_flip]
    exact (EuclideanSpace.inner_basisFun_real (Fin m) (Q (f s)) i).symm
  constructor
  · intro i
    simp only [hz,project_mean hf]
  · intro i j
    simp only [hz,project_cov hf,Q.symm.inner_map_map,orthonormal_iff_ite.mp e.orthonormal]

end
end Approx
