import Star

/-! Compute the spectral test from fibre averages on the actual finite support. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
open Function
variable {S X Y : Type} [Fintype S] {p : S → ℝ} {m : ℕ}
variable [Fintype X]

open scoped Classical in
def avg (p : S → ℝ) (x : S → X) (h : S → ℝ) (a : X) : ℝ :=
  (∑ s with x s = a, p s * h s) / mass p x a

theorem avg_test (hp : ∀ s, 0 < p s) {x : S → X} (hx : Surjective x) (h : S → ℝ)
    (g : X → ℝ) :
    ∑ s, p s * (avg p x h (x s) * g (x s)) = ∑ s, p s * (h s * g (x s)) := by
  classical
  rw [← push_sum p x (fun a => avg p x h a * g a),
      ← sum_fiberwise univ x (fun s => p s * (h s * g (x s)))]
  apply sum_congr rfl
  intro a _
  rw [← mul_assoc,avg,mul_div_cancel₀ _ (mass_pos hp hx a).ne',sum_mul]
  apply sum_congr rfl
  intro s hs
  rw [(mem_filter.mp hs).2,mul_assoc]

theorem avg_mem (hp : ∀ s, 0 < p s) {x : S → X} (hx : Surjective x) {h : S → ℝ}
    (hh : ∑ s, p s * h s = 0) : liftCol p (avg p x h ∘ x) ∈ view p x := by
  constructor
  · rw [lift_center hp]
    simpa [hh] using avg_test hp hx h (fun _ => 1)
  · intro s t e
    change √(p s) * avg p x h (x s) / √(p s) = √(p t) * avg p x h (x t) / √(p t)
    rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hp s)).ne',
      mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hp t)).ne',e]

omit [Fintype X] in
theorem view_rep (hp : ∀ s, 0 < p s) {x : S → X} (v : view p x) :
    ∃ g : X → ℝ, v.val = liftCol p (g ∘ x) := by
  obtain ⟨g,e⟩ := (factorsThrough_iff _).mp v.property.2
  refine ⟨g,?_⟩
  ext s
  change v.val s = √(p s) * (g ∘ x) s
  rw [← e]
  exact (mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hp s)).ne').symm

theorem projection_is_avg (hp : ∀ s, 0 < p s) {x : S → X} (hx : Surjective x)
    {h : S → ℝ} (hh : ∑ s, p s * h s = 0) :
    ((view p x).orthogonalProjectionOnto (liftCol p h)).val = liftCol p (avg p x h ∘ x) := by
  let t : view p x := ⟨_,avg_mem hp hx hh⟩
  suffices (view p x).orthogonalProjectionOnto (liftCol p h) = t from congrArg Subtype.val this
  apply ext_inner_right ℝ
  intro v
  obtain ⟨g,hg⟩ := view_rep hp v
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,Submodule.coe_inner,hg]
  change _ = ⟪liftCol p (avg p x h ∘ x),liftCol p (g ∘ x)⟫_ℝ
  rw [inner_lift hp,inner_lift hp]
  exact (avg_test hp hx h g).symm

theorem projected_col (hp : ∀ s, 0 < p s) {x : S → X} (hx : Surjective x)
    {h : S → Vec m} (hh : White p h) (j : Fin m) :
    (projected p x (cols p h) (axes m j)).val =
      liftCol p (avg p x (fun s => h s j) ∘ x) := by
  unfold projected
  rw [← (axes m).coe_toBasis,Basis.constr_basis]
  exact projection_is_avg hp hx (hh.1 j)

theorem conditional_gram (hp : ∀ s, 0 < p s) {x : S → X} (hx : Surjective x)
    {h : S → Vec m} (hh : White p h) (i j : Fin m) :
    ⟪projected p x (cols p h) (axes m i),projected p x (cols p h) (axes m j)⟫_ℝ =
    ∑ a, mass p x a * (avg p x (fun s => h s i) a * avg p x (fun s => h s j) a) := by
  rw [Submodule.coe_inner,projected_col hp hx hh,projected_col hp hx hh,inner_lift hp,
    push_sum p x (fun a => avg p x (fun s => h s i) a * avg p x (fun s => h s j) a)]
  rfl

theorem cross_is_avg (hp : ∀ s, 0 < p s) {x : S → X} (hx : Surjective x) {y : S → Y}
    (u : view p y) (h : S → ℝ) (he : u.val = liftCol p h) :
    (cross p y x u).val = liftCol p (avg p x h ∘ x) := by
  have hm := u.property.1
  rw [he,lift_center hp] at hm
  change ((view p x).orthogonalProjectionOnto u.val).val = _
  rw [he,projection_is_avg hp hx hm]

end
end Approx
