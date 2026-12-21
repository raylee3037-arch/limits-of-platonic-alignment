import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! The physical indices are labelled. Each unordered cut is represented once.
The characteristic polynomial is that of the real row Gram, with zeros retained. -/
namespace Blind
noncomputable section
open Matrix
open scoped Matrix
abbrev Tri (I : Type) := I → I → I → ℝ

variable {I J : Type} [Fintype I] [Fintype J]

open scoped Classical in
def dataOf (M : Matrix I J ℝ) := (M.rank, (M * Mᵀ).charpoly)

theorem same_data {M N : Matrix I J ℝ} (h : M * Mᵀ = N * Nᵀ) :
    dataOf M = dataOf N := by
  unfold dataOf
  rw [← rank_self_mul_transpose M, ← rank_self_mul_transpose N, h]

open scoped Classical in
theorem reverse_data {M N : Matrix I J ℝ} (h : dataOf M = dataOf N) :
    dataOf Mᵀ = dataOf Nᵀ := by
  unfold dataOf at *
  simp only [Prod.mk.injEq, transpose_transpose, rank_transpose] at *
  refine ⟨h.1, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card I) (Polynomial.X_ne_zero (R := ℝ)))
  rw [← charpoly_mul_comm' M Mᵀ, ← charpoly_mul_comm' N Nᵀ, h.2]

def flat (T : Tri I) : Matrix I (I × I) ℝ := Matrix.of fun i jk => T i jk.1 jk.2
def second (T : Tri I) : Tri I := fun j i k => T i j k
def third (T : Tri I) : Tri I := fun k i j => T i j k
def gram (T : Tri I) := flat T * (flat T)ᵀ
def grams (T : Tri I) := (gram T, gram (second T), gram (third T))
def cuts (T : Tri I) := (dataOf (flat T), dataOf (flat (second T)), dataOf (flat (third T)))

theorem gram_eval (T : Tri I) (a b : I) :
    gram T a b = ∑ j, ∑ k, T a j k * T b j k := by
  simp [gram, Matrix.mul_apply, Fintype.sum_prod_type, flat]

theorem cuts_of_grams {T V : Tri I} (h : grams T = grams V) : cuts T = cuts V := by
  simp only [grams, Prod.mk.injEq] at h
  exact congrArg₂ Prod.mk (same_data h.1)
    (congrArg₂ Prod.mk (same_data h.2.1) (same_data h.2.2))

variable [DecidableEq I]
def delta (i j : I) : ℝ := if i = j then 1 else 0
def unit3 (i j k : I) : ℝ := delta i j * delta i k
def wt (z a : I) : ℝ := if a = z then Real.sqrt (Fintype.card I - 1 : ℝ) else Real.sqrt 2
def heavy (z : I) : Tri I := fun i j k => wt z i * unit3 i j k
def wire (z i j : I) : ℝ := if i = z then 0 else delta i j
def cw (z : I) : Tri I := fun i j k =>
  delta i z * wire z j k + delta j z * wire z i k + delta k z * wire z i j

theorem weight_sq (z i : I) : wt z i ^ 2 = if i = z then (Fintype.card I : ℝ) - 1 else 2 := by
  have : Nonempty I := ⟨z⟩
  have hn : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  by_cases h : i = z <;> simp [wt,h,Real.sq_sqrt (sub_nonneg.mpr hn),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem heavy_gram (z : I) :
    gram (heavy z) = diagonal (fun i => wt z i ^ 2) := by
  ext i j
  rw [gram_eval]
  by_cases hij : i = j
  · subst j
    simp [heavy, unit3, delta, ite_mul, mul_ite, sq]
  · simp [heavy, unit3, delta, hij, ite_mul, mul_ite]

omit [Fintype I] in
theorem wire_symm (z i j : I) : wire z i j = wire z j i := by
  by_cases h : i = j
  · rw [h]
  simp [wire, delta, h,Ne.symm h]

omit [Fintype I] in
theorem cw_head (z j k : I) : cw z z j k = wire z j k := by
  simp [cw, wire, delta]

omit [Fintype I] in
theorem cw_tail {z i : I} (h : i ≠ z) (j k : I) :
    cw z i j k = delta j z * delta i k + delta k z * delta i j := by
  simp [cw, wire, delta,h]

theorem cw_gram (z : I) :
    gram (cw z) = diagonal (fun i => wt z i ^ 2) := by
  ext i j
  rw [gram_eval,diagonal_apply,weight_sq]
  by_cases hi : i = z <;> by_cases hj : j = z
  · subst i; subst j
    simp only [cw_head, ite_true]
    have hh : ∀ b, (∑ c, wire z b c * wire z b c) = 1 - delta b z := by
      intro b
      by_cases h : b = z <;> simp [wire, delta, h]
    simp [hh, Finset.sum_sub_distrib, delta]
  · subst i
    simp [cw_head,cw_tail hj,wire,delta,hj,Ne.symm hj,mul_add,mul_ite,Finset.sum_add_distrib]
  · subst j
    simp_rw [mul_comm ((cw z) i _ _) ((cw z) z _ _)]
    simp [cw_head,cw_tail hi,wire,delta,hi,mul_add,mul_ite,Finset.sum_add_distrib]
  · by_cases h : i = j
    · subst j
      norm_num [cw_tail hi,delta,hi,mul_add,mul_ite,Finset.sum_add_distrib]
    · simp [cw_tail hi,cw_tail hj,delta,h,hi,hj,
        mul_add,mul_ite,Finset.sum_add_distrib]

omit [Fintype I] in
theorem symm_cw (z : I) : second (cw z) = cw z ∧ third (cw z) = cw z := by
  constructor <;> funext i j k <;> simp only [second, third, cw]
  · rw [wire_symm z j i]; ring
  · rw [wire_symm z j i,wire_symm z k i]; ring

theorem symm_heavy (z : I) : second (heavy z) = heavy z ∧ third (heavy z) = heavy z := by
  constructor <;> funext i j k <;> simp only [second,third,heavy,unit3,delta]
  all_goals split_ifs <;> grind

theorem equal_grams (z : I) : grams (heavy z) = grams (cw z) := by
  simp only [grams, (symm_cw z).1, (symm_cw z).2, (symm_heavy z).1, (symm_heavy z).2,
    heavy_gram, cw_gram]

theorem full_rank (z : I) (hd : 1 < Fintype.card I) :
    (flat (heavy z)).rank = Fintype.card I ∧ (flat (cw z)).rank = Fintype.card I := by
  have hr : ∀ i, wt z i ^ 2 ≠ 0 := by
    intro i
    rw [weight_sq]
    have : (1:ℝ) < Fintype.card I := by exact_mod_cast hd
    split <;> linarith
  rw [← rank_self_mul_transpose, ← rank_self_mul_transpose (flat (cw z))]
  change (gram (heavy z)).rank = _ ∧ (gram (cw z)).rank = _
  rw [heavy_gram,cw_gram, rank_diagonal]
  simp [hr]

end
end Blind
