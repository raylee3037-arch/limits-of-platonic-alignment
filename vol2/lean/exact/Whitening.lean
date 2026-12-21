import Rigid

/-! Counting centered, whitened scalar functions on a weighted finite support.
Weights are on the actual support. With probability weights, White means mean
zero and identity covariance. Scaling the weights just rescales the functions. -/

namespace Align
noncomputable section
open Finset Module WithLp
open scoped InnerProductSpace
variable {S C : Type} [Fintype S] [Fintype C] {m : ℕ}

def White (p : S → ℝ) (f : S → Vec m) : Prop :=
  (∀ i, ∑ s, p s * f s i = 0) ∧
  (∀ i j, ∑ s, p s * (f s i * f s j) = if i = j then 1 else 0)

def root (p : S → ℝ) : EuclideanSpace ℝ S := toLp 2 (fun s => Real.sqrt (p s))

def centered (p : S → ℝ) : Submodule ℝ (EuclideanSpace ℝ S) := (ℝ ∙ root p)ᗮ

theorem dim_centered [Nonempty S] {p : S → ℝ} (hp : ∀ s, 0 < p s) :
    finrank ℝ (centered p) + 1 = Fintype.card S := by
  obtain ⟨s⟩ := ‹Nonempty S›
  have hn : root p ≠ 0 := by
    intro h
    have e := congrArg (fun v : EuclideanSpace ℝ S => v s) h
    exact (Real.sqrt_pos.mpr (hp s)).ne' e
  rw [centered, add_comm, ← finrank_span_singleton (K := ℝ) hn,
    Submodule.finrank_add_finrank_orthogonal, finrank_euclideanSpace]

theorem inner_coords (x y : EuclideanSpace ℝ S) :
    ⟪x,y⟫_ℝ = ∑ s, x s * y s := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Pi.star_apply, star_trivial, mul_comm]

def liftCol (p : S → ℝ) (u : S → ℝ) : EuclideanSpace ℝ S :=
  toLp 2 fun s => Real.sqrt (p s) * u s

theorem inner_lift {p : S → ℝ} (hp : ∀ s, 0 < p s) (u v : S → ℝ) :
    ⟪liftCol p u, liftCol p v⟫_ℝ = ∑ s, p s * (u s * v s) := by
  rw [inner_coords]
  apply sum_congr rfl
  intro s _
  change Real.sqrt (p s) * u s * (Real.sqrt (p s) * v s) = _
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hp s).le]

theorem lift_center {p : S → ℝ} (hp : ∀ s, 0 < p s) (u : S → ℝ) :
    liftCol p u ∈ centered p ↔ ∑ s, p s * u s = 0 := by
  have e : root p = liftCol p (fun _ => 1) := by simp [root,liftCol]
  rw [centered, Submodule.mem_orthogonal_singleton_iff_inner_right, e, inner_lift hp]
  simp

/-- This is a count of orthogonal directions, not a count of independent bits. -/
theorem white_iff [Nonempty S] {p : S → ℝ} (hp : ∀ s, 0 < p s) (m : ℕ) :
    (∃ f : S → Vec m, White p f) ↔ m + 1 ≤ Fintype.card S := by
  rw [← dim_centered hp, Nat.add_le_add_iff_right]
  constructor
  · rintro ⟨f,hμ,hcov⟩
    let v : Fin m → centered p := fun i =>
      ⟨liftCol p (fun s => f s i), (lift_center hp _).mpr (hμ i)⟩
    have ho : Orthonormal ℝ v := by
      rw [orthonormal_iff_ite]
      intro i j
      change ⟪liftCol p (fun s => f s i), liftCol p (fun s => f s j)⟫_ℝ = _
      rw [inner_lift hp]
      exact hcov i j
    simpa using ho.linearIndependent.fintype_card_le_finrank
  intro hd
  let b := stdOrthonormalBasis ℝ (centered p)
  let e := Fin.castLEEmb hd
  let v : Fin m → centered p := fun i => b (e i)
  have ho : Orthonormal ℝ v := b.orthonormal.comp e e.injective
  let f : S → Vec m := fun s => toLp 2 (fun i => (v i).val s / Real.sqrt (p s))
  have col (i : Fin m) : liftCol p (fun s => f s i) = (v i).val := by
    ext s
    change Real.sqrt (p s) * ((v i).val s / Real.sqrt (p s)) = _
    exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hp s)).ne'
  refine ⟨f,fun i => ?_,fun i j => ?_⟩
  · rw [← lift_center hp (fun s => f s i), col]
    exact (v i).property
  · rw [← inner_lift hp (fun s => f s i) (fun s => f s j), col, col]
    exact (orthonormal_iff_ite.mp ho) i j

open scoped Classical in
def mass (p : S → ℝ) (c : S → C) (a : C) : ℝ := ∑ s with c s = a, p s

omit [Fintype C] in
theorem mass_pos {p : S → ℝ} (hp : ∀ s, 0 < p s) {c : S → C} (hc : Function.Surjective c)
    (a : C) : 0 < mass p c a := by
  classical
  obtain ⟨s,hs⟩ := hc a
  exact sum_pos (fun t _ => hp t) ⟨s,by simp [hs]⟩

theorem push_sum (p : S → ℝ) (c : S → C) (u : C → ℝ) :
    (∑ a, mass p c a * u a) = ∑ s, p s * u (c s) := by
  classical
  rw [← sum_fiberwise univ c (fun s => p s * u (c s))]
  apply sum_congr rfl
  intro a _
  rw [mass,sum_mul]
  apply sum_congr rfl
  intro s hs
  rw [(mem_filter.mp hs).2]

theorem white_comp (p : S → ℝ) (c : S → C) (u : C → Vec m) :
    White p (u ∘ c) ↔ White (mass p c) u := by
  unfold White
  simp only [Function.comp_apply]
  exact and_congr
    (forall_congr' fun i => by rw [push_sum p c (fun a => u a i)])
    (forall_congr' fun i => forall_congr' fun j => by
      rw [push_sum p c (fun a => u a i * u a j)])

end
end Align
