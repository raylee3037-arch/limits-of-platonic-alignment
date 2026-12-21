import Margins
import Mathlib.Algebra.Group.Fin.Basic

/-! An orthogonal matrix acting on the first mode of a Latin-square indicator
tensor. Its entries may be signed. Every cut Gram and every pair table is fixed. -/
namespace Align
noncomputable section
open Finset Blind
open scoped Matrix
variable {I : Type} {L : I → I → I}

structure Latin (L : I → I → I) : Prop where
  row : ∀ j, Function.Bijective (L j)
  col : ∀ k, Function.Bijective (fun j => L j k)

theorem latin_exists (I : Type) [Fintype I] [Nonempty I] : ∃ L : I → I → I, Latin L := by
  have : NeZero (Fintype.card I) := ⟨Fintype.card_ne_zero⟩
  let e := Fintype.equivFin I
  exact ⟨fun j k => e.symm (e j + e k),
    fun j => (e.trans ((Equiv.addLeft (e j)).trans e.symm)).bijective,
    fun k => (e.trans ((Equiv.addRight (e k)).trans e.symm)).bijective⟩

def cube (L : I → I → I) (U : Matrix I I ℝ) : Tri I := fun i j k => U i (L j k)

variable [Fintype I]

theorem latin_row (l : Latin L) (j : I) (u : I → ℝ) :
    (∑ k, u (L j k)) = ∑ i, u i := (Equiv.ofBijective _ (l.row j)).sum_comp u

theorem latin_col (l : Latin L) (k : I) (u : I → ℝ) :
    (∑ j, u (L j k)) = ∑ i, u i := (Equiv.ofBijective _ (l.col k)).sum_comp u

variable [DecidableEq I] {U : Matrix I I ℝ}

theorem c_dot (h : Uᵀ * U = 1) (a b : I) : (∑ i, U i a * U i b) = delta a b := by
  simpa [Matrix.mul_apply,Matrix.one_apply,delta] using congrArg (fun M => M a b) h

theorem r_dot (h : Uᵀ * U = 1) (a b : I) : (∑ i, U a i * U b i) = delta a b := by
  have h' : U * Uᵀ = 1 := mul_eq_one_comm.mp h
  simpa [Matrix.mul_apply,Matrix.one_apply,delta] using congrArg (fun M => M a b) h'

theorem cube_grams (l : Latin L) (h : Uᵀ * U = 1) :
    let D := (Fintype.card I : ℝ) • (1 : Matrix I I ℝ)
    grams (cube L U) = (D,D,D) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change gram (cube L U) = _
    ext a b
    rw [gram_eval]
    have e (j : I) : (∑ k, cube L U a j k * cube L U b j k) = delta a b :=
      (latin_row l j (fun i => U a i * U b i)).trans (r_dot h a b)
    simp [e,delta,Matrix.one_apply]
  · change gram (second (cube L U)) = _
    ext a b
    rw [gram_eval,sum_comm]
    have e (k : I) : (∑ i, U i (L a k) * U i (L b k)) = delta a b := by
      rw [c_dot h]
      simp only [delta, show L a k = L b k ↔ a = b from (l.col k).injective.eq_iff]
    simp [second,cube,e,delta,Matrix.one_apply]
  · change gram (third (cube L U)) = _
    ext a b
    rw [gram_eval,sum_comm]
    have e (j : I) : (∑ i, U i (L j a) * U i (L j b)) = delta a b := by
      rw [c_dot h]
      simp only [delta,(l.row j).injective.eq_iff]
    simp [third,cube,e,delta,Matrix.one_apply]

theorem cube_pairs (l : Latin L) (h : Uᵀ * U = 1) :
    let J : Sq I := fun _ _ => 1
    pairs (cube L U) = (J,J,J) := by
  have row (i : I) : ∑ a, (U i a)^2 = 1 := by simp [sq,r_dot h,delta]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i j
    exact (latin_row l j (fun a => U i a ^ 2)).trans (row i)
  · funext i k
    exact (latin_col l k (fun a => U i a ^ 2)).trans (row i)
  · funext j k
    change (∑ i, U i (L j k)^2) = 1
    simp [sq,c_dot h,delta]

theorem cube_same (l : Latin L) (h : Uᵀ * U = 1) :
    grams (cube L U) = grams (cube L 1) ∧ observations (cube L U) = observations (cube L 1) := by
  have hi : (1 : Matrix I I ℝ)ᵀ * 1 = 1 := by simp
  have g := (cube_grams l h).trans (cube_grams l hi).symm
  exact ⟨g,congrArg₂ Prod.mk (cuts_of_grams g) ((cube_pairs l h).trans (cube_pairs l hi).symm)⟩

theorem local_rotation (L : I → I → I) (U : Matrix I I ℝ) (i j k : I) :
    cube L U i j k = ∑ a, U i a * cube L 1 a j k := by
  simp [cube,Matrix.one_apply,mul_ite]

end
end Align
