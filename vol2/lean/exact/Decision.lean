import Sampling

/-! Testing exact existence with no lower bound on a positive corruption level.
A test can use all n matched triples. Its answer is a probability in [0,1].
For 1 ≤ m < d the two hypotheses coincide with feasibility and infeasibility. -/
namespace Align
noncomputable section
open Finset Blind
open scoped Matrix
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {S : Matrix I I ℝ}

def ceilings (L : I → I → I) (S : Matrix I I ℝ) (n : ℕ) : Set ℝ :=
  {r | ∃ test : Batch I n → ℝ, (∀ b, 0 ≤ test b ∧ test b ≤ 1) ∧
    1 - accept (cube L 1) test ≤ r ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → accept (cube L (turn S ε)) test ≤ r}

omit [DecidableEq I] [Nonempty I] in
theorem near_one (I : Type) [Fintype I] (n : ℕ) {x : ℝ} (hx : x < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ x < hit I ε ^ n := by
  let ε := min 1 ((1-x)/((n:ℝ)+1))
  have he : 0 < ε := lt_min zero_lt_one (div_pos (sub_pos.mpr hx) (by positivity))
  have he' : ε ≤ 1 := min_le_left _ _
  have he'' : ε * ((n:ℝ)+1) ≤ 1-x :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hq : 1 - ε ≤ hit I ε := le_add_of_nonneg_right (by positivity)
  have hp := one_add_mul_sub_le_pow (show (-1:ℝ) ≤ hit I ε by linarith) n
  have hc := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) n)
  exact ⟨ε,he,he',by nlinarith⟩

omit [DecidableEq I] [Nonempty I] in
theorem half_accept (T : Tri I) (h : ∑ s, prob T s = 1) (n : ℕ) :
    accept T (fun _ : Batch I n => (1:ℝ)/2) = 1/2 := by
  rw [accept,← sum_mul,iid_one T h,one_mul]

theorem minimax (L : I → I → I) (h : Conference S) (n : ℕ) :
    IsLeast (ceilings L S n) (1/2) := by
  constructor
  · refine ⟨fun _ => 1/2,by intro; norm_num,?_,?_⟩
    · rw [half_accept _ (clean_one L)]; norm_num
    · intro ε h₀ h₁
      exact (half_accept _ (prob_one _ (col_one L (turn_orth h h₀.le h₁))) n).le
  rintro r ⟨test,ht,hc,hn⟩
  by_contra! hr
  obtain ⟨ε,h₀,h₁,hq⟩ := near_one I n (show 2*r < 1 by linarith)
  have e := (testing_sharp L h h₀.le h₁ n).2
    (show 1 - accept (cube L 1) test + accept (cube L (turn S ε)) test ∈
      errorSums (cube L 1) (cube L (turn S ε)) n from ⟨test,ht,rfl⟩)
  linarith [hn ε h₀ h₁]

/-- Nontrivial testing problem, with the existential hypotheses checked. -/
theorem exact_decision {L : I → I → I} (l : Latin L) (h : Conference S)
    {m : ℕ} (hm : 0 < m) (hd : m + 1 ≤ Fintype.card I) (n : ℕ) :
    Split (cube L 1) m ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      observations (cube L (turn S ε)) = observations (cube L 1) ∧
      ¬ Split (cube L (turn S ε)) m) ∧ IsLeast (ceilings L S n) (1/2) := by
  refine ⟨(clean_split l m).mpr hd,fun ε h₀ h₁ => ⟨(path_same l h h₀.le h₁).2,?_⟩,
    minimax L h n⟩
  rw [path_iff l h h₀.le h₁ m]
  simp [h₀.ne',hm.ne']

end
end Align
