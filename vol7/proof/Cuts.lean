import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

/-! Row/column permutations for cuts, with all times at a site bundled.
The free high entry on either side is a function on the entire time set.
The other row/column data, including all low histories, are arbitrary. -/
namespace Suspension
noncomputable section
open scoped Classical
open Finset
variable {T A B G : Type} [AddCommGroup G] {L : ℕ}

theorem carry_split (a b : ℕ) (hl : 0 < L) :
    (a+b)/L = (a%L+b)/L + (a/L) := by
  have e : a+b = a%L+b + L*(a/L) := by
    rw [add_right_comm, Nat.mod_add_div]
  rw [e,Nat.add_mul_div_left _ _ hl]

def residual (b : ℕ) (w : ZMod L) := (w - (b : ZMod L)).val

theorem residue_recovered {w : ZMod L} {a b : ℕ} (hw : w = (a:ZMod L) + b) :
    residual b w = a%L := by
  rw [residual,hw,add_sub_cancel_right,ZMod.val_natCast]

def shiftPair (d : A → G) : (A × G) ≃ (A × G) where
  toFun x := (x.1,x.2 + d x.1)
  invFun x := (x.1,x.2 - d x.1)
  left_inv x := by simp
  right_inv x := by simp

variable (a : A → T → ℕ) (b : B → T → ℕ) (w : B → T → ZMod L)
  (δ : G)

def rowShift (L : ℕ) : (A × (T → G)) ≃ (A × (T → G)) :=
  shiftPair fun i t => (a i t/L) • δ

def colShift : (B × (T → G)) ≃ (B × (T → G)) :=
  shiftPair fun j t => - (((residual (b j t) (w j t)+b j t)/L) • δ)

def lowCompatible (i : A) (j : B) :=
  ∀ t, w j t = (a i t : ZMod L) + b j t

def flatSupport (r : A × (T → G)) (c : B × (T → G)) :=
  lowCompatible a b w r.1 c.1 ∧ ∀ t, c.2 t = r.2 t

def carriedSupport (r : A × (T → G)) (c : B × (T → G)) :=
  lowCompatible a b w r.1 c.1 ∧
    ∀ t, c.2 t = r.2 t + ((a r.1 t+b c.1 t)/L) • δ

variable [NeZero L]

theorem cut_permutation (r : A × (T → G)) (c : B × (T → G)) :
    carriedSupport a b w δ r c ↔
    flatSupport a b w (rowShift a δ L r) (colShift b w δ c) := by
  change (_ ∧ _) ↔ lowCompatible a b w r.1 c.1 ∧
    ∀ t, c.2 t + -(((residual (b c.1 t) (w c.1 t)+b c.1 t)/L) • δ)
         = r.2 t + (a r.1 t/L) • δ
  apply and_congr_right
  intro h
  apply forall_congr'
  intro t
  rw [residue_recovered (h t), carry_split _ _ (NeZero.pos L), add_smul]
  constructor
  · intro e
    rw [e]
    abel
  · intro e
    rw [← sub_eq_add_neg] at e
    rw [sub_eq_iff_eq_add.mp e]
    abel

theorem identical_entries {V : Type} [Zero V] (weight : A → B → V)
    (r : A × (T → G)) (c : B × (T → G)) :
    (if carriedSupport a b w δ r c then weight r.1 c.1 else 0) =
    (if flatSupport a b w (rowShift a δ L r) (colShift b w δ c)
      then weight (rowShift a δ L r).1 (colShift b w δ c).1 else 0) := by
  simp only [cut_permutation]
  rfl

/-- Projection completeness of the underlying group-sum relation.
Given the specified total and every coordinate except one, the missing
coordinate has exactly one extension. -/
theorem missing_coordinate (p s : G) : ∃! x : G, s+x=p :=
  ⟨p-s,by abel,fun y h => by rw [← h];abel⟩

end
end Suspension
