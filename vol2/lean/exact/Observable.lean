import Path

/-! The Gram of the coefficients is different from the Gram after squaring.
For a nonnegative table its positive overlaps have no sign cancellation. -/
namespace Align
noncomputable section
open Finset Blind
open scoped Matrix
variable {I : Type} [Fintype I]

def squared (T : Tri I) : Tri I := fun a j k => T a j k ^ 2

theorem positive_overlap {T : Tri I} (h : ∀ a j k, 0 ≤ T a j k) (a b : I) :
    0 < gram T a b ↔ ∃ j k, T a j k ≠ 0 ∧ T b j k ≠ 0 := by
  simp only [gram,Matrix.mul_apply,Matrix.transpose_apply,flat,Matrix.of_apply]
  constructor
  · intro e
    by_contra! hn
    have hz (p : I × I) : T a p.1 p.2 * T b p.1 p.2 = 0 := by
      by_cases ha : T a p.1 p.2 = 0
      · rw [ha,zero_mul]
      rw [hn _ _ ha,mul_zero]
    simp [hz] at e
  · rintro ⟨j,k,ha,hb⟩
    exact sum_pos' (fun p _ => mul_nonneg (h _ _ _) (h _ _ _))
      ⟨(j,k),mem_univ _,mul_pos ((h _ _ _).lt_of_ne ha.symm) ((h _ _ _).lt_of_ne hb.symm)⟩

theorem squared_overlap (T : Tri I) (a b : I) :
    0 < gram (squared T) a b ↔ ∃ j k, T a j k ≠ 0 ∧ T b j k ≠ 0 := by
  rw [positive_overlap (T := squared T) (fun _ _ _ => sq_nonneg _)]
  simp [squared]

variable [Nonempty I] [DecidableEq I] {L : I → I → I}
    {S : Matrix I I ℝ} {ε : ℝ}

omit [Nonempty I] in
theorem delta_dot (a b : I) : (∑ i, delta a i * delta b i) = delta a b := by
  simp [delta]

omit [Nonempty I] in
theorem delta_sum (a : I) : (∑ i, delta a i) = 1 := by simp [delta]

/-- Divide this identity by d to get the Gram of the marginally normalized
joint probability matrix of the actual views A and (J,K). -/
theorem squared_gram (l : Latin L) (h : Conference S) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1)
    (a b : I) :
    gram (squared (cube L (turn S ε))) a b =
      Fintype.card I * (1-ε)^2 * delta a b + (1 - (1-ε)^2) := by
  let d : ℝ := Fintype.card I
  have hd : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let u : I → ℝ := fun i => ((1-ε)*delta a i + ε/d)*((1-ε)*delta b i + ε/d)
  have line (j : I) : (∑ k, squared (cube L (turn S ε)) a j k *
      squared (cube L (turn S ε)) b j k) = ∑ i, u i := by
    simp only [squared,cube,turn_sq h h₀ h₁]
    exact latin_row l j u
  have expand (i : I) : u i =
      (1-ε)^2 * (delta a i * delta b i) +
      (1-ε)*(ε/d) * delta a i + (1-ε)*(ε/d) * delta b i + (ε/d)^2 := by
    unfold u
    ring
  rw [gram_eval]
  simp only [line,expand,sum_add_distrib,← mul_sum,delta_dot,delta_sum,
    sum_const,card_univ,nsmul_eq_mul,mul_one]
  dsimp only [d]
  field_simp
  ring

end
end Align
