import Link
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
variable {P T : Type} [Fintype T]

def mistake (x : Joint P T) (d : P × (T → Bool)) : ℝ :=
  ∑ t, if d.2 t then x.2 d.1 t else x.1 d.1 t

theorem vote_error (x : Joint P T) (h : isJoint x) (d : P × (T → Bool)) :
    votes (contrast x) d = 1-2*mistake x d := by
  change (∑ t, (x.1 d.1 t-x.2 d.1 t) * (if d.2 t then 1 else -1)) = _
  rw [mistake,← (h d.1).2.2,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  split <;> rw [(h d.1).2.2] <;> ring

variable [Fintype P]

def tested (S : Set (Joint P T)) (α : ℝ) :=
  ∃ q : P × (T → Bool) → ℝ, (∀ d, 0 ≤ q d) ∧ (∑ d, q d = 1) ∧
    ∀ x ∈ S, (∑ d, q d * mistake x d) ≤ α

theorem risk_payoff (S : Set (Joint P T)) (h : ∀ x ∈ S, isJoint x) (α : ℝ) :
    tested S α ↔ feasible (votes '' (contrast '' S)) (1-2*α) := by
  have rule (q : P × (T → Bool) → ℝ) (e : ∑ d, q d = 1)
      (x : Joint P T) (hx : x ∈ S) :
      (1-2*α ≤ evalMix q (votes (contrast x))) ↔ (∑ d, q d*mistake x d) ≤ α := by
    have eq : evalMix q (votes (contrast x)) = 1-2*(∑ d, q d*mistake x d) := by
      change (∑ d, q d*votes (contrast x) d) = _
      simp only [vote_error x (h x hx),mul_sub,mul_one,sum_sub_distrib,e]
      rw [mul_sum]
      congr 1
      apply sum_congr rfl
      intro _ _
      ring
    rw [eq];constructor <;> intro <;> linarith
  constructor
  · rintro ⟨q,p,e,z⟩
    refine ⟨q,p,e,?_⟩
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact (rule q e x hx).mpr (z x hx)
  · rintro ⟨q,p,e,z⟩
    exact ⟨q,p,e,fun x hx => (rule q e x hx).mp (z _ ⟨_,⟨x,hx,rfl⟩,rfl⟩)⟩

variable [Nonempty P]

theorem active_risk_iff (S : Set (Joint P T)) (ne : S.Nonempty)
    (h : ∀ x ∈ S, isJoint x) (α : ℝ) :
    tested S α ↔ ∀ x ∈ convexHull ℝ S, ∃ p,
       1-2*α ≤ ∑ t, |x.1 p t-x.2 p t| := by
  rw [risk_payoff S h,active_test_iff _ (ne.image contrast),← LinearMap.image_convexHull]
  constructor
  · exact fun z x hx => z _ ⟨x,hx,rfl⟩
  · rintro z _ ⟨x,hx,rfl⟩
    exact z x hx

theorem risk_entropy_iff (S : Set (Joint P T)) (ne : S.Nonempty)
    (h : ∀ x ∈ S, isJoint x) (α : ℝ) :
    tested S α ↔ ∀ x ∈ convexHull ℝ S, ∃ p, ∃ r : T → ℝ,
      (∀ t, refinement (x.1 p t) (x.2 p t) (r t)) ∧ ∑ t, r t ≤ 2*α*log 2 :=
  (risk_payoff S h α).trans (terminal_profile S ne h α)

#print axioms vote_error
#print axioms risk_payoff
#print axioms active_risk_iff
#print axioms risk_entropy_iff

end
end ActiveID
