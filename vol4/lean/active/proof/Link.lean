import Minimax
import Entropy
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

abbrev Joint (P T : Type) := (P → T → ℝ) × (P → T → ℝ)

def isJoint (x : Joint P T) := ∀ p, (∀ t, 0 ≤ x.1 p t) ∧ (∀ t, 0 ≤ x.2 p t) ∧
    ∑ t, (x.1 p t+x.2 p t) = 1

def contrast : Joint P T →ₗ[ℝ] (P → T → ℝ) :=
  LinearMap.fst ℝ _ _ - LinearMap.snd ℝ _ _

theorem joint_convex : Convex ℝ {x : Joint P T | isJoint x} := by
  intro x hx y hy a b ha hb e p
  obtain ⟨h1,h2,h⟩ := hx p
  obtain ⟨g1,g2,g⟩ := hy p
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  refine ⟨fun t => add_nonneg (mul_nonneg ha (h1 t)) (mul_nonneg hb (g1 t)),
          fun t => add_nonneg (mul_nonneg ha (h2 t)) (mul_nonneg hb (g2 t)),?_⟩
  simp only [sum_add_distrib,← mul_sum] at h g ⊢
  linarith [congrArg (fun t : ℝ => a*t) h,congrArg (fun t : ℝ => b*t) g]

theorem profile_iff (a b : T → ℝ) (pos : ∀ t, 0 ≤ a t)
    (neg : ∀ t, 0 ≤ b t) (one : ∑ i, (a i+b i) = 1) (α : ℝ) :
    1-2*α ≤ ∑ t, |a t - b t| ↔
      ∃ r : T → ℝ, (∀ t, refinement (a t) (b t) (r t)) ∧ ∑ t, r t ≤ 2*α*log 2 := by
  have e := minority_identity a b one
  have l : 0 < log 2 := log_pos (by norm_num)
  have h := fun t => refinement_min (pos t) (neg t)
  constructor
  · intro k
    refine ⟨fun t => 2*min (a t) (b t)*log 2,fun t => (h t).1,?_⟩
    rw [← sum_mul,← mul_sum]
    exact mul_le_mul_of_nonneg_right (by linarith) l.le
  · rintro ⟨r,hr,c⟩
    have bound : (∑ t, 2*min (a t) (b t)*log 2) ≤ 2*α*log 2 :=
      (sum_le_sum fun t _ => (h t).2 (hr t)).trans c
    rw [← sum_mul,← mul_sum] at bound
    linarith [le_of_mul_le_mul_right bound l]

variable [Fintype P] [Nonempty P]

/-- Exact threshold using a *single common prior* and an optimal refinement
that leaves classification risk unchanged. This refers to finite real masses.
The number-theoretic scalar realization is a separate paper argument. -/
theorem terminal_profile (S : Set (Joint P T)) (hne : S.Nonempty)
    (hn : ∀ x ∈ S, isJoint x) (α : ℝ) :
    feasible (votes '' (contrast '' S)) (1-2*α) ↔
      ∀ x ∈ convexHull ℝ S, ∃ p, ∃ r : T → ℝ,
        (∀ t, refinement (x.1 p t) (x.2 p t) (r t)) ∧ ∑ t, r t ≤ 2*α*log 2 := by
  have valid : convexHull ℝ S ⊆ {x | isJoint x} :=
    convexHull_min (fun x hx => hn x hx) joint_convex
  have e (x : Joint P T) (hx : x ∈ convexHull ℝ S) (p : P) :=
    profile_iff (x.1 p) (x.2 p) (valid hx p).1 (valid hx p).2.1 (valid hx p).2.2 α
  rw [active_test_iff _ (hne.image contrast),← LinearMap.image_convexHull]
  constructor
  · intro h x hx
    obtain ⟨p,z⟩ := h _ ⟨x,hx,rfl⟩
    exact ⟨p,(e x hx p).mp z⟩
  · rintro h _ ⟨x,hx,rfl⟩
    obtain ⟨p,z⟩ := h x hx
    exact ⟨p,(e x hx p).mpr z⟩

#print axioms joint_convex
#print axioms profile_iff
#print axioms terminal_profile

end
end ActiveID
