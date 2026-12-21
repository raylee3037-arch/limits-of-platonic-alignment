import Coverage

/-! Trace deficit for a selected band of a symmetric world operator.
The eigenvalues may have either sign. Bounds are expressed per full frame. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
variable {n m : ℕ}

theorem band_bound (s : Finset (Fin n)) (v w : Fin n → ℝ) {l a b r : ℝ}
    (h : ∀ i ∈ s, a ≤ v i ∧ v i ≤ r) (ht : ∀ i ∉ s, l ≤ v i ∧ v i ≤ b)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (mass : ∑ i, w i = (s.card : ℝ)) :
    let d := (s.card : ℝ) - ∑ i ∈ s, w i
    let q := (∑ i ∈ s, v i) - ∑ i, v i * w i
    (a-b)*d ≤ q ∧ q ≤ (r-l)*d := by
  let d := (s.card : ℝ) - ∑ i ∈ s, w i
  have hc : ∑ i ∈ sᶜ, w i = d := by
    rw [← sum_add_sum_compl s w] at mass
    unfold d
    linarith only [mass]
  have hs : ∑ i ∈ s, (1 - w i) = d := by simp [sum_sub_distrib,d]
  have e : (∑ i ∈ s, v i) - ∑ i, v i * w i =
      (∑ i ∈ s, v i * (1 - w i)) - ∑ i ∈ sᶜ, v i * w i := by
    rw [← sum_add_sum_compl s (fun i => v i * w i)]
    simp only [mul_sub,mul_one,sum_sub_distrib]
    ring
  have a₁ : a * d ≤ ∑ i ∈ s, v i * (1 - w i) := by
    rw [← hs,mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (h i hi).1
      (sub_nonneg.mpr (hw i).2)
  have a₂ : ∑ i ∈ s, v i * (1 - w i) ≤ r * d := by
    rw [← hs,mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (h i hi).2
      (sub_nonneg.mpr (hw i).2)
  have b₁ : l * d ≤ ∑ i ∈ sᶜ, v i * w i := by
    rw [← hc,mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (ht i (mem_compl.mp hi)).1 (hw i).1
  have b₂ : ∑ i ∈ sᶜ, v i * w i ≤ b * d := by
    rw [← hc,mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (ht i (mem_compl.mp hi)).2 (hw i).1
  dsimp only
  rw [e,sub_mul,sub_mul]
  exact ⟨sub_le_sub a₁ b₂,sub_le_sub a₂ b₁⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Band (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n m : ℕ) where
  op : E →ₗ[ℝ] E
  basis : OrthonormalBasis (Fin n) ℝ E
  eigen : Fin n → ℝ
  diagonal : ∀ i, op (basis i) = eigen i • basis i
  take : Fin m ↪ Fin n
  bottom : ℝ
  inside : ℝ
  outside : ℝ
  top : ℝ
  gap : outside ≤ inside
  band : ∀ i ∈ univ.image take, inside ≤ eigen i ∧ eigen i ≤ top
  rest : ∀ i ∉ univ.image take, bottom ≤ eigen i ∧ eigen i ≤ outside
  range_ok : bottom ≤ top

def ideal (B : Band E n m) := B.basis ∘ B.take

def excess (B : Band E n m) (u : Fin m → E) : ℝ :=
  2 * ((∑ i ∈ univ.image B.take, B.eigen i) - ∑ j, ⟪B.op (u j),u j⟫_ℝ)

theorem trace_expand (B : Band E n m) (u : Fin m → E) :
    ∑ j, ⟪B.op (u j),u j⟫_ℝ = ∑ i, B.eigen i * ∑ j, ⟪B.basis i,u j⟫_ℝ^2 := by
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  conv_lhs => lhs; rw [← B.basis.sum_repr' (u j)]
  simp only [map_sum,map_smul,B.diagonal,sum_inner,real_inner_smul_left]
  exact sum_congr rfl fun _ _ => by ring

theorem selected_energy (B : Band E n m) {u : Fin m → E} (hu : Orthonormal ℝ u) :
    2 * (B.inside - B.outside) * (m - overlap (ideal B) u) ≤ excess B u ∧
    excess B u ≤ 2 * (B.top - B.bottom) * (m - overlap (ideal B) u) := by
  let w (i : Fin n) := ∑ j, ⟪B.basis i,u j⟫_ℝ^2
  have hw (i : Fin n) : 0 ≤ w i ∧ w i ≤ 1 :=
    ⟨sum_nonneg (fun _ _ => sq_nonneg _),local_cap B.basis.orthonormal hu i⟩
  have e (j : Fin m) : ∑ i, ⟪B.basis i,u j⟫_ℝ^2 = 1 := by
    have he := B.basis.sum_inner_mul_inner (u j) (u j)
    rw [real_inner_self_eq_norm_sq,hu.norm_eq_one,one_pow] at he
    refine Eq.trans (sum_congr rfl (fun i _ => ?_)) he
    rw [sq,real_inner_comm (u j)]
  have hc : (univ.image B.take).card = m := by simp [card_image_of_injective _ B.take.injective]
  have hmass : ∑ i, w i = ((univ.image B.take).card : ℝ) := by
    unfold w
    rw [sum_comm,hc]
    simp [e]
  have hi := band_bound _ B.eigen w B.band B.rest hw hmass
  have ho : ∑ i ∈ univ.image B.take, w i = overlap (ideal B) u :=
    sum_image B.take.injective.injOn
  dsimp only at hi
  rw [hc,ho] at hi
  rw [excess,trace_expand]
  unfold w at hi
  constructor <;> linarith only [hi.1,hi.2]

end
end Approx
