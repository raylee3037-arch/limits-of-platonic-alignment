import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace ActiveID
noncomputable section
open Finset
open scoped Classical InnerProductSpace

open Real

/-- The binary entropy chord bound, in nats. -/
theorem fair_chord {p : ℝ} (hp : 0 ≤ p) (h : p ≤ 2⁻¹) :
    (2*p)*log 2 ≤ binEntropy p := by
  have e := strictConcave_binEntropy.concaveOn.2
    (show (2:ℝ)⁻¹ ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)
    (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)
    (show 0 ≤ 2*p by positivity)
    (show 0 ≤ 1-2*p by linarith)
    (show 2*p+(1-2*p) = 1 by ring)
  simpa only [smul_eq_mul,binEntropy_two_inv,binEntropy_zero,mul_zero,
    add_zero,show 2*p*(2:ℝ)⁻¹ = p by ring] using e

def hc (a b : ℝ) := (a+b)*binEntropy (a/(a+b))

theorem hc_zero_right {a : ℝ} (ha : 0 ≤ a) : hc a 0 = 0 := by
  rcases ha.eq_or_lt with h|h
  · simp [hc,← h]
  simp [hc,h.ne']

theorem hc_diagonal {a : ℝ} (ha : 0 ≤ a) : hc a a = 2*a*log 2 := by
  rcases ha.eq_or_lt with h|h
  · simp [hc,← h]
  have e : a/(a+a) = 2⁻¹ := by field_simp; ring
  rw [hc,e,binEntropy_two_inv];ring

theorem hc_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2*min a b*log 2 ≤ hc a b := by
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have h1 : a=0 := by linarith
    have h2 : b=0 := by linarith
    simp [hc,h1,h2]
  have aux (x : ℝ) (hx : 0 ≤ x) (h2 : x+x ≤ a+b) :
      2*x*log 2 ≤ (a+b)*binEntropy (x/(a+b)) := by
    have l := fair_chord (div_nonneg hx h.le)
      ((div_le_iff₀ h).mpr (by linarith : x ≤ 2⁻¹ * (a+b)))
    apply le_trans _ (mul_le_mul_of_nonneg_left l h.le)
    apply le_of_eq
    field_simp
  rcases le_total a b with z|z
  · rw [min_eq_left z]
    exact aux a ha (by linarith)
  · have e : b/(a+b) = 1-a/(a+b) := by field_simp; ring
    have l := aux b hb (by linarith)
    rw [e,binEntropy_one_sub] at l
    rw [min_eq_right z]
    exact l

/-- Finite splits of one record. No Bayes advantage means the sum of
minority masses is unchanged. Only an analytical auxiliary, never a sensor. -/
def refinement (a b r : ℝ) :=
  ∃ (I : Type) (_fi : Fintype I) (x y : I → ℝ),
    (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ y i) ∧ ∑ i, x i = a ∧ ∑ i, y i = b ∧
    ∑ i, min (x i) (y i) = min a b ∧ ∑ i, hc (x i) (y i) = r

theorem refinement_min {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsLeast {r | refinement a b r} (2*min a b*log 2) := by
  let m := min a b
  have hm : 0 ≤ m := le_min ha hb
  have h1 : 0 ≤ a-m := sub_nonneg.mpr (min_le_left _ _)
  have h2 : 0 ≤ b-m := sub_nonneg.mpr (min_le_right _ _)
  have h3 : min (a-m) (b-m) = 0 ∧ hc (a-m) (b-m) = 0 := by
    rcases le_total a b with e|e
    · have l : a-m = 0 := sub_eq_zero.mpr (min_eq_left e).symm
      rw [l,min_eq_left h2];simp [hc]
    · have l : b-m = 0 := sub_eq_zero.mpr (min_eq_right e).symm
      rw [l,min_eq_right h1,hc_zero_right h1];simp
  constructor
  · refine ⟨Bool,inferInstance,(fun i => if i then m else a-m),
      (fun i => if i then m else b-m),?_,?_,?_,?_,?_,?_⟩
    · intro i;cases i <;> simp [hm,h1]
    · intro i;cases i <;> simp [hm,h2]
    · simp
    · simp
    · simp [h3.1,show min a b = m from rfl]
    · simp [h3.2,hc_diagonal hm,show min a b = m from rfl]
  · rintro _ ⟨I,fi,x,y,hx,hy,_,_,e,rfl⟩
    rw [← e,mul_sum,sum_mul]
    exact sum_le_sum fun i _ => hc_lower (hx i) (hy i)

theorem minority_identity {T : Type} [Fintype T] (a b : T → ℝ)
    (one : ∑ i, (a i+b i) = 1) :
    2*(∑ i, min (a i) (b i)) = 1 - ∑ i, |a i-b i| := by
  rw [← one,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  rcases le_total (a i) (b i) with e|e
  · rw [min_eq_left e,abs_of_nonpos (sub_nonpos.mpr e)];ring
  · rw [min_eq_right e,abs_of_nonneg (sub_nonneg.mpr e)];ring

#print axioms fair_chord
#print axioms hc_zero_right
#print axioms hc_diagonal
#print axioms hc_lower
#print axioms refinement_min
#print axioms minority_identity

end
end ActiveID
