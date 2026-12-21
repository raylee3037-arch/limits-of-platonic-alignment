import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.LinearAlgebra.Matrix.Orthogonal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Spectral bound in principal coordinates. A basis of the ambient space may
turn arbitrarily relative to the eigenbasis of the conditional-mean operator. -/
namespace Stable
noncomputable section
open Matrix Finset

variable {X : Type} [Fintype X] [DecidableEq X]

theorem stochastic_trace {R : Matrix X X ℝ} (h : R ∈ doublyStochastic ℝ X)
    {p v : X → ℝ} (m : Monovary p v) :
    p ⬝ᵥ (R *ᵥ v) ≤ p ⬝ᵥ v := by
  obtain ⟨w,hw,h1,hR⟩ := exists_eq_sum_perm_of_mem_doublyStochastic h
  rw [← hR,sum_mulVec,dotProduct_sum]
  calc
    _ ≤ ∑ σ, w σ * (p ⬝ᵥ v) := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [smul_mulVec,permMatrix_mulVec,dotProduct_smul,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (m.sum_mul_comp_perm_le_sum_mul (σ := σ)) (hw σ)
    _ = _ := by rw [← Finset.sum_mul,h1,one_mul]

def sqMatrix (R : Matrix X X ℝ) := Matrix.of fun i j => R i j ^ 2

theorem square_stochastic {R : Matrix X X ℝ} (h : R ∈ orthogonalGroup X ℝ) :
    sqMatrix R ∈ doublyStochastic ℝ X := by
  refine mem_doublyStochastic_iff_sum.mpr ⟨fun _ _ => sq_nonneg _,?_,?_⟩
  · intro i
    have u := congrArg (fun q : Matrix X X ℝ => q i i)
      ((mem_orthogonalGroup_iff X ℝ).mp h)
    simpa [mul_apply,sqMatrix,pow_two] using u
  intro i
  have u := congrArg (fun q : Matrix X X ℝ => q i i)
    ((mem_orthogonalGroup_iff' X ℝ).mp h)
  simpa [mul_apply,sqMatrix,pow_two] using u

theorem mirror_id {x : ℝ} (l : 0 ≤ x) (u : x ≤ 1) (a b : ℝ) :
    (a*Real.sqrt (1-x/2)+b*Real.sqrt (x/2))^2+
      (a*Real.sqrt (1-x/2)-b*Real.sqrt (x/2))^2 = a^2*(2-x)+b^2*x := by
  have c := Real.sq_sqrt (show 0 ≤ 1-x/2 by linarith)
  have s := Real.sq_sqrt (show 0 ≤ x/2 by linarith)
  nlinarith only [congrArg (fun t => 2*a^2*t) c,congrArg (fun t => 2*b^2*t) s]

theorem mirror_angle {x : ℝ} (l : 0 ≤ x) (u : x ≤ 1) :
    let a := Real.sqrt (1-x/2)
    let b := Real.sqrt (x/2)
    a^2+b^2 = 1 ∧ a^2-b^2 = 1-x ∧ (b- -b)^2 = 2*x := by
  have c := Real.sq_sqrt (show 0 ≤ 1-x/2 by linarith)
  have s := Real.sq_sqrt (show 0 ≤ x/2 by linarith)
  dsimp only
  exact ⟨by linarith,by linarith,by linarith⟩

variable {I J : Type} [Fintype I] [Fintype J]
abbrev Axes (I J : Type) := I ⊕ (I ⊕ J)
def envelopeWeights (x : I → ℝ) (b : J → ℝ) : Axes I J → ℝ :=
  Sum.elim (fun i => 2-x i) (Sum.elim x (fun j => 2*b j))
def leadingSum (p : Axes I J → ℝ) (b : J → ℝ) :=
  (∑ i, p (.inl i)) + ∑ j, p (.inr (.inr j))*b j
def pairCost (p : Axes I J → ℝ) (x : I → ℝ) :=
  ∑ i, (p (.inl i)-p (.inr (.inl i)))*x i

theorem diagonal_trace (p : Axes I J → ℝ) (x : I → ℝ) (b : J → ℝ) :
    p ⬝ᵥ envelopeWeights x b = 2*leadingSum p b - pairCost p x := by
  unfold leadingSum pairCost
  simp only [dotProduct,Fintype.sum_sum_type,envelopeWeights,Sum.elim_inl,Sum.elim_inr]
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib,mul_left_comm _ (2:ℝ),
    mul_comm _ (2:ℝ),← Finset.mul_sum]
  ring

def plusProfile (R : Matrix (Axes I J) (Axes I J) ℝ) (x : I → ℝ) (b : J → ℝ)
    (k : Axes I J) :=
  (∑ i, (R k (.inl i)*Real.sqrt (1-x i/2)+R k (.inr (.inl i))*Real.sqrt (x i/2))^2)
    + ∑ j, (R k (.inr (.inr j)))^2*b j

def minusProfile (R : Matrix (Axes I J) (Axes I J) ℝ) (x : I → ℝ) (b : J → ℝ)
    (k : Axes I J) :=
  (∑ i, (R k (.inl i)*Real.sqrt (1-x i/2)-R k (.inr (.inl i))*Real.sqrt (x i/2))^2)
    + ∑ j, (R k (.inr (.inr j)))^2*b j

theorem joint_profile (R : Matrix (Axes I J) (Axes I J) ℝ)
    {x : I → ℝ} (h : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (b : J → ℝ) :
    plusProfile R x b + minusProfile R x b =
    sqMatrix R *ᵥ envelopeWeights x b := by
  funext k
  simp only [Pi.add_apply,plusProfile,minusProfile,mulVec,dotProduct,Fintype.sum_sum_type,
    sqMatrix,Matrix.of_apply,envelopeWeights,Sum.elim_inl,Sum.elim_inr]
  rw [add_add_add_comm,← Finset.sum_add_distrib]
  simp_rw [show ∀ i,
      (R k (.inl i)*Real.sqrt (1-x i/2)+R k (.inr (.inl i))*Real.sqrt (x i/2))^2+
      (R k (.inl i)*Real.sqrt (1-x i/2)-R k (.inr (.inl i))*Real.sqrt (x i/2))^2 =
      R k (.inl i)^2*(2-x i)+R k (.inr (.inl i))^2*x i from
      fun i => mirror_id (h i).1 (h i).2 _ _]
  rw [Finset.sum_add_distrib]
  simp only [mul_left_comm _ (2:ℝ),← Finset.mul_sum]
  ring

variable [DecidableEq I] [DecidableEq J]
theorem pair_budget {R : Matrix (Axes I J) (Axes I J) ℝ}
    (ort : R ∈ orthogonalGroup (Axes I J) ℝ)
    {x : I → ℝ} (h : ∀ i, 0 ≤ x i ∧ x i ≤ 1) {b : J → ℝ}
    {p : Axes I J → ℝ} (order : Monovary p (envelopeWeights x b))
    {e₁ e₂ : ℝ}
    (lo : leadingSum p b - p ⬝ᵥ plusProfile R x b ≤ e₁)
    (hi : leadingSum p b - p ⬝ᵥ minusProfile R x b ≤ e₂) :
    pairCost p x ≤ e₁+e₂ := by
  have q := stochastic_trace (square_stochastic ort) order
  rw [← joint_profile R h b,dotProduct_add,diagonal_trace] at q
  linarith

end
end Stable
