import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Distribution-free testing of reuse. Codes are permutations of each port's
alphabet, fixed for the whole experiment. An arbitrary randomized test takes
values in [0,1]. No independence assumptions between ports are needed. -/
namespace StableViews
noncomputable section
open Finset
open scoped Classical

variable {I T X S S' K : Type} [Fintype S] [Fintype S'] [Fintype K]

/-- A finite union bound. Apply to events (port, unordered sample pair). -/
theorem hit_bound (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (h1 : ∑ s, p s = 1)
    (good : S → Prop) (hit : K → S → ℝ)
    (cover : ∀ s, (if good s then 0 else 1 : ℝ) ≤ ∑ k, hit k s)
    (b : ℝ) (hb : ∀ k, ∑ s, p s * hit k s ≤ b) :
    1 - (Fintype.card K : ℝ)*b ≤ ∑ s, if good s then p s else 0 := by
  have h : (∑ s, p s) - (∑ s, if good s then p s else 0) ≤
      (Fintype.card K : ℝ)*b := by
    calc
      _ = ∑ s, (p s - if good s then p s else 0) := by rw [sum_sub_distrib]
      _ ≤ ∑ s, ∑ k, p s * hit k s := by
        refine sum_le_sum fun s _ => ?_
        rw [← mul_sum]
        have a := mul_le_mul_of_nonneg_left (cover s) (hp s)
        by_cases g : good s <;> simpa [g] using a
      _ = ∑ k, ∑ s, p s * hit k s := sum_comm
      _ ≤ ∑ _k : K, b := sum_le_sum fun k _ => hb k
      _ = _ := by simp
  rw [h1] at h
  linarith

variable [Fintype I] [Fintype T] [Fintype X] [DecidableEq I] [DecidableEq X]
abbrev Code (I X : Type) := I → Equiv.Perm X
abbrev Sample (I T X : Type) := I → T → X
def recode (σ : Code I X) (x : Sample I T X) : Sample I T X := fun i t => σ i (x i t)
def distinct (x : Sample I T X) : Prop := ∀ i, Function.Injective (x i)
def totalTest (φ : Sample I T X → ℝ) (x : Sample I T X) : ℝ :=
  ∑ σ : Code I X, φ (recode σ x)

/-- The unknown code symmetrizes every collision-free transcript identically. -/
theorem same_transcript (φ : Sample I T X → ℝ) (x y : Sample I T X)
    (hx : distinct x) (hy : distinct y) : totalTest φ x = totalTest φ y := by
  choose π hπ using fun i => Equiv.Perm.exists_extending_pair (y i) (x i) (hy i) (hx i)
  let e : Code I X ≃ Code I X :=
    { toFun := fun σ i => (π i).trans (σ i)
      invFun := fun σ i => (π i).symm.trans (σ i)
      left_inv := by intro σ; funext i; ext t; simp
      right_inv := by intro σ; funext i; ext t; simp }
  unfold totalTest
  apply Fintype.sum_equiv e
  intro σ
  apply congrArg φ
  funext i t
  exact (congrArg (σ i) (hπ i t)).symm

def risk (p : S → ℝ) (d : S → Sample I T X) (φ : Sample I T X → ℝ) (σ : Code I X) :=
  ∑ s, p s * φ (recode σ (d s))

theorem average_risk (φ : Sample I T X → ℝ) (hφ : ∀ x, 0 ≤ φ x)
    (r : Sample I T X) (hr : distinct r)
    (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (d : S → Sample I T X)
    (a : ℝ) (hm : a ≤ ∑ s, if distinct (d s) then p s else 0) :
    a * totalTest φ r ≤ ∑ σ, risk p d φ σ := by
  have ht : ∀ x, 0 ≤ totalTest φ x :=
    fun x => sum_nonneg fun σ _ => hφ (recode σ x)
  calc
    _ ≤ (∑ s, if distinct (d s) then p s else 0) * totalTest φ r :=
          mul_le_mul_of_nonneg_right hm (ht r)
    _ ≤ ∑ s, p s * totalTest φ (d s) := by
      rw [sum_mul]
      refine sum_le_sum fun s _ => ?_
      by_cases g : distinct (d s)
      · rw [ite_eq_left g,same_transcript φ (d s) r g hr]
      · rw [ite_eq_right g,zero_mul]; exact mul_nonneg (hp s) (ht _)
    _ = _ := by
      unfold risk totalTest
      simp only [mul_sum]
      exact sum_comm

omit [Fintype T] in
theorem complement_total (φ : Sample I T X → ℝ) (r : Sample I T X) :
    totalTest φ r + totalTest (fun x => 1 - φ x) r = Fintype.card (Code I X) := by
  unfold totalTest
  rw [← sum_add_distrib]
  simp

/-- Some fixed code has error at least half of the common collision-free mass
on one of the two models. The code does not vary from draw to draw. -/
theorem detection_lower (φ : Sample I T X → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (r : Sample I T X) (hr : distinct r) (a : ℝ)
    (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (d : S → Sample I T X)
    (hm : a ≤ ∑ s, if distinct (d s) then p s else 0)
    (q : S' → ℝ) (hq : ∀ s, 0 ≤ q s) (f : S' → Sample I T X)
    (hn : a ≤ ∑ s, if distinct (f s) then q s else 0) :
    ∃ σ : Code I X, a / 2 ≤ risk p d φ σ ∨ a / 2 ≤ risk q f (fun x => 1 - φ x) σ := by
  let ψ := fun x => 1 - φ x
  have A := average_risk φ (fun x => (hφ x).1) r hr p hp d a hm
  have B := average_risk ψ (fun x => sub_nonneg.mpr (hφ x).2) r hr q hq f a hn
  have H := add_le_add A B
  rw [← mul_add,show totalTest φ r + totalTest ψ r = _ from complement_total φ r,
      ← sum_add_distrib] at H
  by_contra h
  have u : ∀ σ : Code I X, risk p d φ σ + risk q f ψ σ < a := by
    intro σ
    have l : risk p d φ σ < a / 2 :=
      lt_of_not_ge (fun g => h ⟨σ,Or.inl g⟩)
    have m : risk q f ψ σ < a / 2 :=
      lt_of_not_ge (fun g => h ⟨σ,Or.inr g⟩)
    linarith
  have t : (∑ σ : Code I X, (risk p d φ σ + risk q f ψ σ)) < ∑ _σ : Code I X, a :=
    sum_lt_sum_of_nonempty univ_nonempty (fun σ _ => u σ)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm] at t
  exact (not_lt_of_ge H) t

end
end StableViews

#print axioms StableViews.hit_bound
#print axioms StableViews.same_transcript
#print axioms StableViews.average_risk
#print axioms StableViews.complement_total
#print axioms StableViews.detection_lower
