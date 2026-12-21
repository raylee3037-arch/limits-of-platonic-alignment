import Coordinates

/-! Every measurement transfers only one row across a pair of cues. -/
namespace Relations
noncomputable section
open Finset Matrix
open scoped Matrix

structure Bridges (C G : Type) (m : ℕ) where
  src : G → C
  dst : G → C
  line : G → Fin m → ℝ

variable {C G : Type} {m : ℕ}

def Match (g : Bridges C G m) (A : C → Ax m) :=
  ∀ e, (A (g.src e)).mulVec (g.line e) = (A (g.dst e)).mulVec (g.line e)
def RigidLabels (g : Bridges C G m) :=
  ∀ A : C → Ax m, (∀ c, Orth (A c)) → Match g A → ∃ R, Orth R ∧ ∀ c, A c=R

def delta (g : Bridges C G m) (A : C → Ax m) (e : G) (j : Fin m) :=
  (A (g.src e)).mulVec (g.line e) j - (A (g.dst e)).mulVec (g.line e) j

variable [Fintype G]
def tension (g : Bridges C G m) (A : C → Ax m) :=
  ∑ e, ∑ j, (delta g A e j)^2

theorem tension_nn (g : Bridges C G m) (A : C → Ax m) : 0 ≤ tension g A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem tension_iff {g : Bridges C G m} {A : C → Ax m} :
    tension g A=0 ↔ Match g A := by
  constructor
  · intro h e
    funext j
    have a := single_le_sum (s:=univ) (f:=fun i => delta g A e i ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ j)
    have b := single_le_sum (s:=univ) (f:=fun k => ∑ i, delta g A k i ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ e)
    have t := le_antisymm ((a.trans b).trans h.le) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp t)
  · intro h
    unfold Match at h
    simp [tension,delta,h]

theorem tension_constant (g : Bridges C G m) (R : Ax m) :
    tension g (fun _ => R)=0 := tension_iff.mpr (fun _ => rfl)

end
end Relations
