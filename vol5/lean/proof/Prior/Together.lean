import Star

/-! The exact all-pairs criterion. Each terminal chooses its representation
once. The auxiliary array z is free, with a quadratic penalty. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
variable {S I : Type} [Fintype S] [Fintype I] {p : S → ℝ} {m : ℕ}
  {V : I → Type}

def bundle (p : S → ℝ) (u : I → S → Vec m) (j : Fin m) : Space S :=
  ∑ i, cols p (u i) j

def pairSum (p : S → ℝ) (u : I → S → Vec m) : ℝ :=
  (∑ i, ∑ k, err p (u i) (u k)) / 2

theorem bundle_score (p : S → ℝ) (u : I → S → Vec m) (z : Fin m → Space S) :
    score z (bundle p u) = ∑ i, score z (cols p (u i)) := by
  simp only [score,bundle,inner_sum]
  rw [sum_comm]

theorem pair_sum_eq (hp : ∀ s, 0 < p s) {u : I → S → Vec m} (hu : ∀ i, White p (u i)) :
    pairSum p u = (Fintype.card I : ℝ)^2 * m - score (bundle p u) (bundle p u) := by
  have e : score (bundle p u) (bundle p u) =
      ∑ i, ∑ k, ∑ j, ⟪cols p (u i) j,cols p (u k) j⟫_ℝ := by
    rw [bundle_score]
    simp only [score,bundle,sum_inner]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [e]
  simp only [pairSum,err_eq hp (hu _) (hu _),sum_sub_distrib,← mul_sum,
    sum_const,card_univ,nsmul_eq_mul]
  ring

theorem complete_square (z w : Fin m → Space S) :
    2 * score z w - score z z ≤ score w w := by
  unfold score
  rw [mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  have h := sq_nonneg ‖z j - w j‖
  rw [norm_sub_sq_real] at h
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  linarith only [h]

def certificate (p : S → ℝ) (v : ∀ i, S → V i) (z : Fin m → Space S) : ℝ :=
  2 * (∑ i, support p (v i) z) - score z z

def Together (p : S → ℝ) (v : ∀ i, S → V i) (m : ℕ) (b : ℝ) : Prop :=
  ∃ (f : ∀ i, V i → Vec m) (Q : I → Rotation m), (∀ i, White p (f i ∘ v i)) ∧
    pairSum p (fun i => Q i ∘ (f i ∘ v i)) ≤ b

theorem necessary_certificate (hp : ∀ s, 0 < p s) (v : ∀ i, S → V i)
    {f : ∀ i, V i → Vec m} (hf : ∀ i, White p (f i ∘ v i)) :
    ∃ z : Fin m → Space S, (Fintype.card I : ℝ)^2 * m - certificate p v z ≤
      pairSum p (fun i => f i ∘ v i) := by
  let u := fun i => f i ∘ v i
  let z := bundle p u
  have h : score z z ≤ ∑ i, support p (v i) z := by
    change score z (bundle p u) ≤ _
    rw [bundle_score]
    exact sum_le_sum fun i _ => score_bound hp _ z (hf i)
  refine ⟨z,?_⟩
  rw [pair_sum_eq hp hf]
  change _ ≤ (Fintype.card I : ℝ)^2 * m - score z z
  unfold certificate
  linarith only [h]

theorem sufficient_certificate (hp : ∀ s, 0 < p s) (v : ∀ i, S → V i)
    (hd : Fits p v m) (z : Fin m → Space S) :
    ∃ (f : ∀ i, V i → Vec m), (∀ i, White p (f i ∘ v i)) ∧
      pairSum p (fun i => f i ∘ v i) ≤ (Fintype.card I : ℝ)^2 * m - certificate p v z := by
  choose f hf he using fun i => score_attain hp z (hd i)
  let u := fun i => f i ∘ v i
  have e : score z (bundle p u) = ∑ i, support p (v i) z := by
    rw [bundle_score]
    exact sum_congr rfl fun i _ => he i
  refine ⟨f,hf,?_⟩
  rw [pair_sum_eq hp hf]
  exact sub_le_sub_left (by rw [certificate,← e]; exact complete_square z (bundle p u)) _

/-- b is the sum over unordered pairs, with no division by the dimension.
The test only contains the observation operators and one array of m columns. -/
theorem together_iff (hp : ∀ s, 0 < p s) (v : ∀ i, S → V i) (m : ℕ) (b : ℝ) :
    Together p v m b ↔ Fits p v m ∧
      ∃ z : Fin m → Space S, (Fintype.card I : ℝ)^2 * m - certificate p v z ≤ b := by
  constructor
  · rintro ⟨f,Q,hf,h⟩
    have hq (i : I) : White p ((Q i ∘ f i) ∘ v i) := white_rotate (hf i) (Q i)
    obtain ⟨z,e⟩ := necessary_certificate hp v hq
    exact ⟨fun i => (local_dimension hp (v i)).mp ⟨f i,hf i⟩,z,e.trans h⟩
  · rintro ⟨hd,z,hz⟩
    obtain ⟨f,hf,e⟩ := sufficient_certificate hp v hd z
    exact ⟨f,fun _ => LinearIsometryEquiv.refl ℝ _,hf,e.trans hz⟩

end
end Approx
