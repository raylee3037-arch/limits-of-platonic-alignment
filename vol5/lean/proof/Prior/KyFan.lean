import Singular

/-! Ky Fan's sum of singular values, including exact attainment,
derived from Bessel's inequality and a scalar threshold. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
variable {r m : ℕ}

theorem fill_first (s : ℕ → ℝ) (hn : ∀ k, 0 ≤ s k) (hs : Antitone s)
    (hm : m ≤ r) (w : Fin r → ℝ) (cap : ∀ i, w i ≤ 1)
    (pos : ∀ i, 0 ≤ w i) (budget : ∑ i, w i ≤ (m : ℝ)) :
    ∑ i : Fin r, s i * w i ≤ ∑ j : Fin m, s j := by
  let extra (i : Fin r) := if i.val < m then s i - s m else 0
  have ex : ∑ i, extra i = ∑ j : Fin m, (s j - s m) := by
    symm
    refine Fintype.sum_of_injective (Fin.castLEEmb hm) (Fin.castLEEmb hm).injective
      _ _ (fun i hi => ite_eq_right (not_lt.mpr (out_of_cast hm i hi))) (fun j => ?_)
    exact (ite_eq_left j.isLt).symm
  calc
    _ ≤ ∑ i, (s m * w i + extra i) := by
      apply sum_le_sum
      intro i _
      by_cases hi : i.val < m
      · rw [show extra i = _ from ite_eq_left hi]
        nlinarith only [mul_nonneg (sub_nonneg.mpr (hs hi.le)) (sub_nonneg.mpr (cap i))]
      · rw [show extra i = _ from ite_eq_right hi,add_zero]
        exact mul_le_mul_of_nonneg_right (hs (not_lt.mp hi)) (pos i)
    _ ≤ s m * m + ∑ j : Fin m, (s j - s m) := by
      rw [sum_add_distrib,← mul_sum,ex]
      exact add_le_add_left (mul_le_mul_of_nonneg_left budget (hn m)) _
    _ = _ := by simp [sum_sub_distrib,mul_comm]

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
theorem bessel {a : Fin r → E} (ha : Orthonormal ℝ a) (x : E) :
    ∑ i, ⟪a i,x⟫_ℝ^2 ≤ ‖x‖^2 := by
  simpa only [Real.norm_eq_abs,sq_abs] using ha.sum_inner_products_le (s := univ) x

omit [FiniteDimensional ℝ E] in
theorem budget_inner {a : Fin r → E} (ha : Orthonormal ℝ a) {u : Fin m → E}
    (hu : Orthonormal ℝ u) : ∑ i, ∑ j, ⟪a i,u j⟫_ℝ^2 ≤ (m : ℝ) := by
  rw [sum_comm]
  calc
    _ ≤ ∑ j, ‖u j‖^2 := sum_le_sum (fun j _ => bessel ha (u j))
    _ = _ := by simp [hu.norm_eq_one]

omit [FiniteDimensional ℝ E] in
theorem local_cap {a : Fin r → E} (ha : Orthonormal ℝ a) {u : Fin m → E}
    (hu : Orthonormal ℝ u) (i : Fin r) : ∑ j, ⟪a i,u j⟫_ℝ^2 ≤ 1 := by
  simpa only [real_inner_comm (a i),ha.norm_eq_one,one_pow] using bessel hu (a i)

theorem ky_upper (T : E →ₗ[ℝ] F) {u : Fin m → E} {v : Fin m → F}
    (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) :
    ∑ j, ⟪T (u j),v j⟫_ℝ ≤ ky T m := by
  let r := min (finrank ℝ E) (finrank ℝ F)
  obtain ⟨a,b,ha,hb,_,expand⟩ := singular_system T (r := r) rfl
  have hm : m ≤ r := le_min (by simpa using hu.linearIndependent.fintype_card_le_finrank)
    (by simpa using hv.linearIndependent.fintype_card_le_finrank)
  let w (i : Fin r) := ((∑ j, ⟪a i,u j⟫_ℝ^2) + ∑ j, ⟪b i,v j⟫_ℝ^2) / 2
  have cap (i : Fin r) : w i ≤ 1 := by
    unfold w
    linarith only [local_cap ha hu i,local_cap hb hv i]
  have pos (i : Fin r) : 0 ≤ w i := by
    unfold w
    positivity
  have budget : ∑ i, w i ≤ (m : ℝ) := by
    unfold w
    rw [← sum_div,sum_add_distrib]
    linarith only [budget_inner ha hu,budget_inner hb hv]
  refine le_trans ?_ (fill_first _ T.singularValues_nonneg T.singularValues_antitone hm w
    cap pos budget)
  simp only [expand]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (T.singularValues_nonneg _)
  unfold w
  rw [← sum_add_distrib,sum_div]
  apply sum_le_sum
  intro j _
  nlinarith only [sq_nonneg (⟪a i,u j⟫_ℝ - ⟪b i,v j⟫_ℝ)]

theorem ky_attain (T : E →ₗ[ℝ] F) (hE : m ≤ finrank ℝ E) (hF : m ≤ finrank ℝ F) :
    ∃ (u : Fin m → E) (v : Fin m → F), Orthonormal ℝ u ∧ Orthonormal ℝ v ∧
      (∀ i, T (u i) = T.singularValues i • v i) ∧ ∑ j, ⟪T (u j),v j⟫_ℝ = ky T m := by
  obtain ⟨a,b,ha,hb,hmap,_⟩ := singular_system T rfl
  let e := Fin.castLEEmb (le_min hE hF)
  refine ⟨a ∘ e,b ∘ e,ha.comp e e.injective,hb.comp e e.injective,
    fun i => hmap (e i),?_⟩
  unfold ky
  apply sum_congr rfl
  intro i _
  simp only [Function.comp_apply,hmap,real_inner_smul_left,real_inner_self_eq_norm_sq,
    hb.norm_eq_one,one_pow,mul_one]
  rfl

end
end Approx
