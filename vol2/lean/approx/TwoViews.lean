import View

/-! The probability law and the two observation maps specify the operator.
The threshold is the total weighted squared error (divide by m for the mean). -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
variable {S X Y : Type} [Fintype S] {p : S → ℝ} {m : ℕ}

def cross (p : S → ℝ) (x : S → X) (y : S → Y) : view p x →ₗ[ℝ] view p y :=
  (view p y).orthogonalProjectionOnto.toLinearMap.comp (view p x).subtype

theorem cross_inner (x : S → X) (y : S → Y) (u : view p x) (v : view p y) :
    ⟪cross p x y u,v⟫_ℝ = ⟪u.val,v.val⟫_ℝ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right v u.val

def PairOK (p : S → ℝ) (x : S → X) (y : S → Y) (m : ℕ) (b : ℝ) : Prop :=
  ∃ (f : X → Vec m) (g : Y → Vec m) (Q : Rotation m),
    White p (f ∘ x) ∧ White p (g ∘ y) ∧ err p (f ∘ x) (Q ∘ (g ∘ y)) ≤ b

def pairFloor (p : S → ℝ) (x : S → X) (y : S → Y) (m : ℕ) : ℝ :=
  2 * m - 2 * ky (cross p x y) m

theorem pair_lower (hp : ∀ s, 0 < p s) (x : S → X) (y : S → Y)
    {f : X → Vec m} {g : Y → Vec m} (hf : White p (f ∘ x)) (hg : White p (g ∘ y))
    (Q : Rotation m) : pairFloor p x y m ≤ err p (f ∘ x) (Q ∘ (g ∘ y)) := by
  have hq : White p ((Q ∘ g) ∘ y) := white_rotate hg Q
  obtain ⟨u,hu,eu⟩ := decode hp x hf
  obtain ⟨v,hv,ev⟩ := decode hp y hq
  change _ ≤ err p (f ∘ x) ((Q ∘ g) ∘ y)
  rw [err_eq hp hf hq]
  simp only [pairFloor,eu,ev,← cross_inner x y]
  linarith only [ky_upper (cross p x y) hu hv]

theorem pair_attain (hp : ∀ s, 0 < p s) {x : S → X} {y : S → Y}
    (hx : m ≤ finrank ℝ (view p x)) (hy : m ≤ finrank ℝ (view p y)) :
    ∃ (f : X → Vec m) (g : Y → Vec m), White p (f ∘ x) ∧ White p (g ∘ y) ∧
      err p (f ∘ x) (g ∘ y) = pairFloor p x y m := by
  obtain ⟨u,v,hu,hv,_,hk⟩ := ky_attain (cross p x y) hx hy
  obtain ⟨f,hf,ef⟩ := encode hp x hu
  obtain ⟨g,hg,eg⟩ := encode hp y hv
  refine ⟨f,g,hf,hg,?_⟩
  rw [err_eq hp hf hg]
  simp only [pairFloor,ef,eg,← cross_inner x y,hk]

theorem pair_iff (hp : ∀ s, 0 < p s) (x : S → X) (y : S → Y) (m : ℕ) (b : ℝ) :
    PairOK p x y m b ↔ m ≤ finrank ℝ (view p x) ∧ m ≤ finrank ℝ (view p y) ∧
      pairFloor p x y m ≤ b := by
  constructor
  · rintro ⟨f,g,Q,hf,hg,h⟩
    exact ⟨(local_dimension hp x).mp ⟨f,hf⟩,(local_dimension hp y).mp ⟨g,hg⟩,
      (pair_lower hp x y hf hg Q).trans h⟩
  · rintro ⟨hx,hy,h⟩
    obtain ⟨f,g,hf,hg,e⟩ := pair_attain hp hx hy
    exact ⟨f,g,LinearIsometryEquiv.refl ℝ _,hf,hg,e.le.trans h⟩

theorem err_zero_iff (hp : ∀ s, 0 < p s) {f g : S → Vec m} :
    err p f g ≤ 0 ↔ ∀ s, f s = g s := by
  constructor
  · intro h s
    have h0 (t : S) (_ : t ∈ univ) : 0 ≤ p t * ‖f t - g t‖^2 :=
      mul_nonneg (hp t).le (sq_nonneg _)
    have hn := (single_le_sum h0 (mem_univ s)).trans h
    have := (mul_eq_zero.mp (le_antisymm hn (h0 s (mem_univ s)))).resolve_left (hp s).ne'
    simpa [sub_eq_zero] using this
  · intro h
    simp [err,h]

theorem exact_pair (hp : ∀ s, 0 < p s) (x : S → X) (y : S → Y) (m : ℕ) :
    Possible p x y m ↔ m ≤ finrank ℝ (view p x) ∧ m ≤ finrank ℝ (view p y) ∧
      (m : ℝ) ≤ ky (cross p x y) m := by
  have h : Possible p x y m ↔ PairOK p x y m 0 := by
    simp only [Possible,PairOK,err_zero_iff hp,Function.comp_apply]
  rw [h,pair_iff hp]
  exact and_congr_right fun _ => and_congr_right fun _ => by
    unfold pairFloor
    constructor <;> intro e <;> linarith only [e]

theorem cross_le_one (p : S → ℝ) (x : S → X) (y : S → Y) (i : ℕ) :
    (cross p x y).singularValues i ≤ 1 := by
  let T := cross p x y
  by_cases h : i < min (finrank ℝ (view p x)) (finrank ℝ (view p y))
  · obtain ⟨a,b,ha,hb,e,_⟩ := singular_system T rfl
    let j : Fin (min (finrank ℝ (view p x)) (finrank ℝ (view p y))) := ⟨i,h⟩
    have ht : ‖T (a j)‖ ≤ ‖a j‖ := (view p y).norm_orthogonalProjectionOnto_apply_le (a j).val
    rw [e,norm_smul,ha.norm_eq_one,hb.norm_eq_one,Real.norm_eq_abs,
      abs_of_nonneg (T.singularValues_nonneg _),mul_one] at ht
    exact ht
  · have hz := T.singularValues_eq_zero_iff_le_finrank_range.mpr
      ((le_min T.finrank_range_le T.range.finrank_le).trans (not_lt.mp h))
    exact hz.le.trans zero_le_one

theorem exact_pair_spectrum (hp : ∀ s, 0 < p s) (x : S → X) (y : S → Y) (m : ℕ) :
    Possible p x y m ↔ m ≤ finrank ℝ (view p x) ∧ m ≤ finrank ℝ (view p y) ∧
      ∀ i : Fin m, (cross p x y).singularValues i = 1 := by
  rw [exact_pair hp]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h i
    have one : (∑ _ : Fin m, (1 : ℝ)) = m := by simp
    by_contra he
    have lt : ky (cross p x y) m < ∑ _ : Fin m, (1 : ℝ) :=
      sum_lt_sum (fun j _ => cross_le_one p x y j)
        ⟨i,mem_univ _,lt_of_le_of_ne (cross_le_one p x y _) he⟩
    exact (not_lt.mpr h) (lt.trans_eq one)
  · intro h
    simp [ky,h]

end
end Approx
