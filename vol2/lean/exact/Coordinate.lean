import Triple
import Energy

/-! The risk and sampling theorems use the same probability law as the
exact theorem. Here it is written on a fixed space including zero entries. -/
namespace Align
noncomputable section
open Blind Finset
open scoped Matrix

variable {I : Type} [Fintype I]
abbrev Triple (I : Type) := I × I × I

def prob (T : Tri I) (s : Triple I) : ℝ :=
  unif (I × I) s.2 * T s.1 s.2.1 s.2.2 ^ 2

def avg (T : Tri I) (u : I → I × I → ℝ) : ℝ :=
  ∑ s : Triple I, prob T s * u s.1 s.2

theorem prob_nonneg (T : Tri I) (s : Triple I) : 0 ≤ prob T s :=
  mul_nonneg (unif_pos _).le (sq_nonneg _)

theorem avg_columns (T : Tri I) (u : I → I × I → ℝ) :
    avg T u = ∑ b : I × I, unif (I × I) b * ∑ a, (T a b.1 b.2)^2 * u a b := by
  rw [avg,Fintype.sum_prod_type,sum_comm]
  simp only [prob,mul_sum,mul_assoc]

theorem sq_total (T : Tri I) (hc : ∀ j k, ∑ a, T a j k ^ 2 = 1) :
    (∑ s, sqMass T s) = (Fintype.card (I × I) : ℝ) := by
  let p : Triple I → Prop := fun s => T s.1 s.2.1 s.2.2 ≠ 0
  let u : Triple I → ℝ := fun s => (T s.1 s.2.1 s.2.2)^2
  have h0 : (∑ s : {s // ¬ p s}, u s.val) = 0 := by
    apply sum_eq_zero
    intro s _
    have h : T s.val.1 s.val.2.1 s.val.2.2 = 0 := not_ne_iff.mp s.property
    simp [u,h]
  have h := Fintype.sum_subtype_add_sum_subtype p u
  rw [h0,add_zero] at h
  change (∑ s : {s // p s}, u s.val) = _
  rw [h,Fintype.sum_prod_type,sum_comm]
  simp only [u,hc,sum_const,card_univ,nsmul_eq_mul,mul_one]

theorem law_prob (T : Tri I) (hc : ∀ j k, ∑ a, T a j k ^ 2 = 1) (s : Event T) :
    law T s = prob T s.val := by
  rw [law,sq_total T hc]
  unfold sqMass prob unif
  ring

theorem prob_one [Nonempty I] (T : Tri I) (hc : ∀ j k, ∑ a, T a j k ^ 2 = 1) :
    ∑ s, prob T s = 1 := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [prob,← mul_sum,hc,mul_one,unif_one]

variable [DecidableEq I] {U : Matrix I I ℝ} {L : I → I → I}

theorem col_one (L : I → I → I) (h : Uᵀ * U = 1) (j k : I) :
    (∑ a, cube L U a j k ^ 2) = 1 := by
  simp [cube,sq,c_dot h,delta]

theorem marginal_right (L : I → I → I) (h : Uᵀ * U = 1) (u : I × I → ℝ) :
    avg (cube L U) (fun _ b => u b) = ∑ b, unif (I × I) b * u b := by
  rw [avg_columns]
  simp only [← sum_mul,col_one L h,one_mul]

theorem marginal_left [Nonempty I] (l : Latin L) (h : Uᵀ * U = 1) (u : I → ℝ) :
    avg (cube L U) (fun a _ => u a) = ∑ i, unif I i * u i := by
  rw [avg,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [prob,← sum_mul]
  have : (∑ b : I × I, unif (I × I) b * (cube L U i b.1 b.2)^2) = unif I i := by
    unfold cube
    rw [latin_expect l (fun a => U i a ^ 2)]
    simp [unif,← mul_sum,sq,r_dot h,delta]
  rw [this]

end
end Align
