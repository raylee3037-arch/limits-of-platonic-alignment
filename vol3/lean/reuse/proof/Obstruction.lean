import Bounds

/-! A world-level exclusion for all functions in an orthonormal dictionary.
For the finite sign model the dictionary is the entire centered Walsh basis.
The dictionary identities and row bounds are explicit hypotheses here. -/
namespace StableViews
noncomputable section
open Finset
open scoped InnerProductSpace

variable {I T J : Type} [Fintype I] [Fintype T] [Fintype J]

theorem row_energy (M : I → I → ℝ) (x : I → ℝ) {L : ℝ}
    (hn : ∀ i j, 0 ≤ M i j) (hs : ∀ i j, M i j = M j i)
    (hr : ∀ i, ∑ j, M i j ≤ L) :
    (∑ i, ∑ j, M i j * x i * x j) ≤ L * ∑ i, x i ^ 2 := by
  have h : (∑ i, ∑ j, M i j * x i * x j) ≤
      (∑ i, ∑ j, (M i j * x i ^ 2 + M j i * x j ^ 2)/2) := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    rw [hs j i]
    nlinarith [mul_nonneg (hn i j) (sq_nonneg (x i - x j))]
  simp only [← sum_div,sum_add_distrib] at h
  have eq : (∑ i, ∑ j, M j i * x j ^ 2) = (∑ i, ∑ j, M i j * x i ^ 2) := sum_comm
  rw [eq,add_self_div_two] at h
  refine h.trans ?_
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)

theorem dictionary_energy (M : T → I → I → ℝ) (x : T → I → ℝ) {L : ℝ}
    (hn : ∀ k i j, 0 ≤ M k i j) (hs : ∀ k i j, M k i j = M k j i)
    (hr : ∀ k i, ∑ j, M k i j ≤ L) (hx : ∀ i, ∑ k, x k i ^ 2 = 1) :
    (∑ k, ∑ i, ∑ j, M k i j * x k i * x k j) ≤ L * (Fintype.card I : ℝ) := by
  calc
    _ ≤ ∑ k, L * ∑ i, x k i ^ 2 := sum_le_sum fun k _ =>
      row_energy _ _ (hn k) (hs k) (hr k)
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_comm]; simp [hx]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem target_energy (f : I → F) {h : F} (hh : ‖h‖ = 1) {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ i, c ≤ ⟪f i,h⟫_ℝ) :
    ((Fintype.card I : ℝ)*c)^2 ≤ ‖∑ i, f i‖^2 := by
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr
  calc
    _ = ∑ _ : I, c := by simp
    _ ≤ ∑ i, ⟪f i,h⟫_ℝ := sum_le_sum fun i _ => hf i
    _ = ⟪∑ i, f i,h⟫_ℝ := (sum_inner _ _ _).symm
    _ ≤ ‖∑ i, f i‖ * ‖h‖ := real_inner_le_norm _ _
    _ = _ := by rw [hh,mul_one]

theorem dictionary_obstruction [Nonempty I] (M : T → I → I → ℝ) (x : T → I → ℝ)
    {L : ℝ} (hn : ∀ k i j, 0 ≤ M k i j) (hs : ∀ k i j, M k i j = M k j i)
    (hr : ∀ k i, ∑ j, M k i j ≤ L) (hx : ∀ i, ∑ k, x k i ^ 2 = 1)
    (w : J → ℝ) (hw : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1)
    (f : J → I → F) (h : J → F) (hh : ∀ e, ‖h e‖ = 1)
    (hgram : (∑ e, w e * ‖∑ i, f e i‖^2) =
      ∑ k, ∑ i, ∑ j, M k i j * x k i * x k j)
    {c : ℝ} (hc : 0 ≤ c) (hf : ∀ e i, c ≤ ⟪f e i,h e⟫_ℝ) :
    (Fintype.card I : ℝ) * c^2 ≤ L := by
  have hp : 0 < (Fintype.card I : ℝ) := by exact_mod_cast (Fintype.card_pos (α := I))
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = ((Fintype.card I : ℝ)*c)^2 := by ring
    _ = ∑ e, w e * ((Fintype.card I : ℝ)*c)^2 := by rw [← sum_mul,h1,one_mul]
    _ ≤ ∑ e, w e * ‖∑ i, f e i‖^2 := sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_left (target_energy _ (hh e) hc (hf e)) (hw e)
    _ = _ := hgram
    _ ≤ _ := dictionary_energy M x hn hs hr hx

/-- A matching construction when the response to the sum has constant row sum. -/
theorem normalized_center [Nonempty I] (f : I → F) {L : ℝ} (hL : 0 < L)
    (hr : ∀ i, ⟪f i,∑ j, f j⟫_ℝ = L) :
    ∃ h : F, ‖h‖ = 1 ∧ ∀ i, 0 < ⟪f i,h⟫_ℝ ∧
      (Fintype.card I : ℝ) * ⟪f i,h⟫_ℝ^2 = L := by
  let z := ∑ i, f i
  have hp : 0 < (Fintype.card I : ℝ) := by exact_mod_cast (Fintype.card_pos (α := I))
  have he : ‖z‖^2 = (Fintype.card I : ℝ)*L := by
    rw [← real_inner_self_eq_norm_sq]
    unfold z
    rw [sum_inner]
    simp [hr]
  have hn : z ≠ 0 := by
    intro h
    rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0)] at he
    exact (mul_pos hp hL).ne he
  refine ⟨unitOut z,unitOut_norm hn,fun i => ?_⟩
  have hi : ⟪f i,z⟫_ℝ = L := hr i
  rw [unitOut,real_inner_smul_right,hi]
  have hnorm := norm_pos_iff.mpr hn
  refine ⟨mul_pos (inv_pos.mpr hnorm) hL,?_⟩
  rw [mul_pow,inv_pow,he]
  field_simp

/-- One strictly positive rank-one correction excludes every admissible
subspace containing two independent vectors. No nestedness assumption. -/
theorem one_correction {V : Type} [AddCommGroup V] [Module ℝ V]
    (Q : V → ℝ) (l : V →ₗ[ℝ] ℝ)
    (hp : ∀ v, v ≠ 0 → 0 < Q v + (l v)^2) (u v : V)
    (hq : ∀ s t : ℝ, Q (s • u + t • v) ≤ 0)
    (ind : ∀ s t : ℝ, s • u + t • v = 0 → s = 0 ∧ t = 0) : False := by
  have h : ∀ s t : ℝ, l (s • u + t • v) = 0 → s = 0 ∧ t = 0 := by
    intro s t hz
    apply ind
    by_contra ne
    have h' := hp _ ne
    rw [hz,zero_pow (by decide : 2 ≠ 0),add_zero] at h'
    exact h'.not_ge (hq s t)
  have a := h (l v) (-l u) (by simp only [map_add,map_smul,smul_eq_mul]; ring)
  have b := h 0 1 (by simpa using a.1)
  exact one_ne_zero b.2

omit [Fintype I] in
/-- Unrestricted functions can interpolate any prescribed finite-support code.
There is no algorithmic or capacity restriction in this statement. -/
theorem injective_lookup {S V W : Type} [Nonempty S]
    (X : I → S → V) (hx : ∀ i, Function.Injective (X i)) (g : S → W) :
    ∃ f : I → V → W, ∀ i s, f i (X i s) = g s := by
  classical
  exact ⟨fun i v => g (Function.invFun (X i) v), fun i s =>
    congrArg g (Function.leftInverse_invFun (hx i) s)⟩

def fairDot (u v : Bool → ℝ) : ℝ :=
  (u false * v false + u true * v true) / 2

/-- Both sensors observe the same fair bit in the first environment.
In the second environment only the second observation is complemented.
Each readout is an arbitrary centered function of the local bit.
Even two freely chosen targets cannot have all four correlations positive. -/
theorem flipped_bit (f g a b : Bool → ℝ)
    (hf : f false + f true = 0) (hg : g false + g true = 0)
    (ha : 0 < fairDot f a) (ga : 0 < fairDot g a)
    (hb : 0 < fairDot f b) (gb : 0 < fairDot (g ∘ Bool.not) b) : False := by
  have eq : fairDot f a * fairDot (g ∘ Bool.not) b = -(fairDot f b * fairDot g a) := by
    unfold fairDot
    simp only [Function.comp_apply,Bool.not_false,Bool.not_true,
      eq_neg_of_add_eq_zero_left hf,eq_neg_of_add_eq_zero_left hg]
    ring
  exact (mul_pos ha gb).not_ge (eq.trans_le (neg_nonpos.mpr (mul_pos hb ga).le))

end
end StableViews

#print axioms StableViews.row_energy
#print axioms StableViews.dictionary_energy
#print axioms StableViews.target_energy
#print axioms StableViews.dictionary_obstruction
#print axioms StableViews.normalized_center
#print axioms StableViews.one_correction
#print axioms StableViews.injective_lookup
#print axioms StableViews.flipped_bit
