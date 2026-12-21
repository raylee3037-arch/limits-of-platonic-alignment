import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace PhysicalID
noncomputable section
open Finset
open scoped Classical InnerProductSpace

/-! Population moments and stability of the scalar free-target criterion. -/
variable {I : Type} [Fintype I]

/-- A binary indicator of probability p, standardized by a. -/
def StdBit (p a : ℝ) : Prop := 0 < p ∧ p < 1 ∧ 0 < a ∧ a^2 = p*(1-p)

theorem odds_sq {p a : ℝ} (hp : StdBit p a) : (p/a)^2 = p/(1-p) := by
  obtain ⟨u,v,w,x⟩ := hp
  rw [div_pow,x]
  field_simp

theorem nested_corr {p q a b : ℝ} (hp : StdBit p a) (hq : StdBit q b) :
    (p-p*q)/(a*b) = (p/a)/(q/b) := by
  obtain ⟨u,_,w,_⟩ := hp
  obtain ⟨x,_,y,z⟩ := hq
  field_simp
  nlinarith [congrArg (fun t => p*t) z]

theorem odds_order {p q a b : ℝ} (hp : StdBit p a) (hq : StdBit q b)
    (h : p ≤ q) : 0 < (p/a)/(q/b) ∧ (p/a)/(q/b) ≤ 1 := by
  have ap := div_pos hp.1 hp.2.2.1
  have bp := div_pos hq.1 hq.2.2.1
  refine ⟨div_pos ap bp,(div_le_one bp).mpr ?_⟩
  have cmp : (p/a)^2 ≤ (q/b)^2 := by
    rw [odds_sq hp,odds_sq hq, div_le_div_iff₀ (sub_pos.mpr hp.2.1) (sub_pos.mpr hq.2.1)]
    linarith
  nlinarith

theorem nested_row {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    a/c = (b/c)*(a/b) := by field_simp

/-- The conditional response of a binary latch. p is its non-trigger probability
after reset, q=p*s in operation. z is the reset indicator on the same input. -/
theorem latch_response {p q a b s : ℝ} (hp : StdBit p a) (hq : StdBit q b)
    (h : q = p*s) (z : ℝ) :
    (s*z-q)/b = ((q/b)/(p/a))*((z-p)/a) := by
  have u := hp.1
  have v := hp.2.2.1
  have w := hq.2.2.1
  rw [h]
  field_simp

/-- Positive gain and offset are absorbed. Reversal is not absorbed. -/
theorem scalar_calibration {g s : ℝ} (hg : g ≠ 0) (hs : 0 < s) (x b m : ℝ) :
    (g*x+b-(g*m+b))/(|g| * s) = (g/|g|)*((x-m)/s) := by
  have hn := abs_pos.mpr hg
  field_simp
  ring

def quad (G : I → I → ℝ) (w : I → ℝ) : ℝ :=
  ∑ i, ∑ j, w i * w j * G i j

theorem quad_transfer (G H : I → I → ℝ) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    {b : ℝ} (hb : ∀ i j, |G i j-H i j| ≤ b) :
    |quad G w - quad H w| ≤ b := by
  unfold quad
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, ∑ j, w i*w j*b := by
      apply sum_le_sum
      intro i _
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro j _
      rw [← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg (hw i) (hw j))]
      exact mul_le_mul_of_nonneg_left (hb i j) (mul_nonneg (hw i) (hw j))
    _ = b := by simp only [← sum_mul, ← mul_sum, ht, mul_one, one_mul]

theorem corr_transfer {raw rho prod observed b : ℝ}
    (h1 : |raw - rho| ≤ b) (h2 : |prod - 1| ≤ b)
    (h3 : |observed| ≤ 1) (h4 : raw = observed * prod) :
    |observed - rho| ≤ 2*b := by
  have eq : observed - rho = (raw - rho) - observed*(prod-1) := by rw [h4]; ring
  rw [eq]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  linarith [mul_le_mul_of_nonneg_right h3 (abs_nonneg (prod-1))]

theorem missing_edge {a b c d η : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hb : 0 ≤ b) (h : a+b+c=1) (hd : |d| ≤ η) : |2*a*c*d| ≤ η/2 := by
  have h0 : a+c ≤ 1 := by linarith
  have h1 : 2*a*c ≤ 1/2 := by
    nlinarith [sq_nonneg (a-c),pow_le_pow_left₀ (add_nonneg ha hc) h0 2]
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*a*c by positivity)]
  exact (mul_le_mul h1 hd (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem residual_identity (p x y m n : I → ℝ)
    (left : ∑ i, p i * (x i - m i) * n i = 0)
    (right : ∑ i, p i * (y i - n i) * m i = 0) :
    (∑ i, p i * x i * y i) - (∑ i, p i * m i * n i) =
      ∑ i, p i * (x i - m i) * (y i - n i) := by
  calc
    _ = (∑ i, p i * (x i - m i) * (y i - n i)) +
          (∑ i, p i * (x i - m i) * n i) + (∑ i, p i * (y i - n i) * m i) := by
      rw [← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [left,right,add_zero,add_zero]

#print axioms odds_sq
#print axioms nested_corr
#print axioms odds_order
#print axioms nested_row
#print axioms latch_response
#print axioms scalar_calibration
#print axioms quad_transfer
#print axioms corr_transfer
#print axioms missing_edge
#print axioms residual_identity

end
end PhysicalID
