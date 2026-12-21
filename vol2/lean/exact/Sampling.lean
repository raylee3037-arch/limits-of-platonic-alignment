import Risk
import Mathlib.Algebra.Order.Ring.Pow

/-! Full triples are observable here. A test may randomize its answer on
each complete data set. There is no restriction to cut summaries. -/
namespace Align
noncomputable section
open Finset Blind
open scoped Matrix
variable {I : Type} [Fintype I] [DecidableEq I] {L : I → I → I}
    {S : Matrix I I ℝ} {ε : ℝ} {n : ℕ}

abbrev Batch (I : Type) (n : ℕ) := Fin n → Triple I

def iid (T : Tri I) (b : Batch I n) : ℝ := ∏ r, prob T (b r)

def accept (T : Tri I) (test : Batch I n → ℝ) : ℝ := ∑ b, iid T b * test b

def hit (I : Type) [Fintype I] (ε : ℝ) : ℝ := 1-ε+ε/Fintype.card I

def agrees (L : I → I → I) (s : Triple I) := s.1 = L s.2.1 s.2.2

def noBreak (L : I → I → I) (b : Batch I n) : ℝ :=
  ∏ r, if (b r).1 = L (b r).2.1 (b r).2.2 then (1:ℝ) else 0

omit [Fintype I] in
theorem noBreak_iff (L : I → I → I) (b : Batch I n) :
    noBreak L b = 1 ↔ ∀ r, agrees L (b r) := by
  rw [noBreak,Fintype.prod_ite_zero]
  simp [agrees]

omit [Fintype I] in
theorem noBreak_range (L : I → I → I) (b : Batch I n) :
    0 ≤ noBreak L b ∧ noBreak L b ≤ 1 := by
  rw [noBreak,Fintype.prod_ite_zero]
  simp only [prod_const_one]
  split <;> norm_num

omit [DecidableEq I] in
theorem iid_one (T : Tri I) (hp : ∑ s, prob T s = 1) (n : ℕ) :
    (∑ b : Batch I n, iid T b) = 1 := by
  classical
  rw [show (∑ b : Batch I n, iid T b) = ∏ _r : Fin n, ∑ s, prob T s from
    (Fintype.prod_sum (κ := fun _ : Fin n => Triple I) (fun _ s => prob T s)).symm]
  simp [hp]

omit [DecidableEq I] in
theorem iid_nonneg (T : Tri I) (b : Batch I n) : 0 ≤ iid T b :=
  prod_nonneg fun _ _ => prob_nonneg _ _

theorem mass_hit (L : I → I → I) (h : Conference S) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1)
    (s : Triple I) :
    prob (cube L (turn S ε)) s * (if s.1 = L s.2.1 s.2.2 then 1 else 0) =
      hit I ε * prob (cube L 1) s := by
  simp only [prob,cube,turn_sq h h₀ h₁,Matrix.one_apply,delta,hit]
  split <;> ring

theorem sample_overlap (L : I → I → I) (h : Conference S) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1)
    (b : Batch I n) :
    iid (cube L (turn S ε)) b * noBreak L b = hit I ε ^ n * iid (cube L 1) b := by
  rw [iid,noBreak,← prod_mul_distrib]
  simp only [mass_hit L h h₀ h₁,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,iid]

/-- A test returns the probability with which it declares the clean relation.
The probability of accepting the noisy law is at least q^n times its power at zero. -/
theorem testing_bound (L : I → I → I) (h : Conference S) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1)
    (test : Batch I n → ℝ) (ht : ∀ b, 0 ≤ test b) :
    hit I ε ^ n * accept (cube L 1) test ≤ accept (cube L (turn S ε)) test := by
  rw [accept,accept,mul_sum]
  apply sum_le_sum
  intro b _
  rw [← mul_assoc,← sample_overlap L h h₀ h₁]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (iid_nonneg _ b) (noBreak_range L b).2) (ht b)

variable [Nonempty I]

theorem clean_one (L : I → I → I) : ∑ s, prob (cube L 1) s = 1 :=
  prob_one _ (col_one L (by simp))

theorem overlap_attained (L : I → I → I) (h : Conference S) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1)
    (n : ℕ) : accept (cube L (turn S ε)) (noBreak (n := n) L) = hit I ε ^ n := by
  simp only [accept,sample_overlap L h h₀ h₁,← mul_sum,iid_one _ (clean_one L),mul_one]

theorem clean_attained (L : I → I → I) (h : Conference S) (n : ℕ) :
    accept (cube L 1) (noBreak (n := n) L) = 1 := by
  simpa [hit,turn_zero] using overlap_attained L h le_rfl zero_le_one n

/-- At fixed sample size the exact optimal sum of the two testing errors. -/
def errorSums (T V : Tri I) (n : ℕ) : Set ℝ :=
  {r | ∃ test : Batch I n → ℝ, (∀ b, 0 ≤ test b ∧ test b ≤ 1) ∧
    1 - accept T test + accept V test = r}

theorem testing_sharp (L : I → I → I) (h : Conference S) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1)
    (n : ℕ) :
    IsLeast (errorSums (cube L 1) (cube L (turn S ε)) n) (hit I ε ^ n) := by
  constructor
  · exact ⟨noBreak L,noBreak_range L,by
      rw [clean_attained L h,overlap_attained L h h₀ h₁,sub_self,zero_add]⟩
  rintro _ ⟨test,ht,rfl⟩
  have H := testing_bound L h h₀ h₁ test (fun b => (ht b).1)
  have hc : accept (cube L 1) test ≤ 1 := by
    calc
      _ ≤ ∑ b : Batch I n, iid (cube L 1) b :=
        sum_le_sum fun b _ => mul_le_of_le_one_right (iid_nonneg _ b) (ht b).2
      _ = 1 := iid_one _ (clean_one L) n
  have hd : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hq : hit I ε ≤ 1 := by
    have := div_le_self h₀ hd
    unfold hit
    linarith
  have hn : 0 ≤ hit I ε :=
    add_nonneg (sub_nonneg.mpr h₁) (div_nonneg h₀ (by positivity))
  have hle := pow_le_one₀ hn hq (n := n)
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hc)]

end
end Align
