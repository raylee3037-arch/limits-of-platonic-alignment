import Context
import Channels
import Mathlib.Tactic.FieldSimp

/-! Active settings and the released tag conditioned on one probe leaf.
Unused tags have no observation coordinate. The deviation is normalized
to have absolute value at most one. -/
namespace Suspension
noncomputable section
open Finset
open scoped Classical
variable {I X R : Type} [Fintype I] [Fintype X] [Fintype R]

abbrev LiveCell (w : I ⊕ X → R → ℝ) := {r : R // 0<cellMass w r}
def nKeys (I X : Type) [Fintype I] [Fintype X] : ℝ :=
  (Fintype.card I:ℝ)+Fintype.card X
def obsMass (w : I ⊕ X → R → ℝ) (z : I × LiveCell w) :=
  cellMass w z.2.1 / (Fintype.card I * nKeys I X)
def obsShift (w : I ⊕ X → R → ℝ) (z : I × LiveCell w) :=
  (nKeys I X * w (.inl z.1) z.2.1-cellMass w z.2.1) /
  (cellMass w z.2.1 * (nKeys I X-1))

variable {w : I ⊕ X → R → ℝ} {b : ℕ}

theorem live_sum (v : ValidLeaf w b) (x : I ⊕ X) :
    ∑ r : LiveCell w, w x r.val=1 := by
  let s := univ.filter fun r => 0<cellMass w r
  have e : (∑ r ∈ s, w x r)=∑ r : LiveCell w, w x r.val :=
    sum_subtype s (by simp [s]) (w x)
  rw [← e,← v.total x]
  apply sum_subset (subset_univ _)
  intro r _ h
  refine le_antisymm (le_of_not_gt fun t => h ?_) (v.nn _ _)
  exact mem_filter.mpr ⟨mem_univ _,(cell_active v r).mpr ⟨x,t⟩⟩

theorem sum_cells (v : ValidLeaf w b) :
    ∑ r : LiveCell w, cellMass w r.val=nKeys I X := by
  simp only [cellMass,sum_add_distrib]
  rw [sum_comm,sum_comm (s:=univ) (t:=univ (α:=X))]
  simp [live_sum v,nKeys]

variable [Nonempty I] [Nonempty X]

theorem key_two (I X : Type) [Fintype I] [Fintype X] [Nonempty I] [Nonempty X] :
    2≤nKeys I X := by
  unfold nKeys
  exact_mod_cast (show 2 ≤ Fintype.card I+Fintype.card X from
    Nat.add_le_add Fintype.card_pos Fintype.card_pos)

omit [Fintype R] in
theorem key_pos : 0<nKeys I X := by linarith [key_two I X]

omit [Fintype R] in
theorem obs_pos (z : I × LiveCell w) : 0<obsMass w z :=
  div_pos z.2.2 (mul_pos (by positivity) key_pos)

theorem sum_obs (v : ValidLeaf w b) :
    ∑ z, obsMass w z=1 := by
  have hi : (Fintype.card I:ℝ)≠0 := by positivity
  have hn : nKeys I X≠0 := key_pos.ne'
  simp only [obsMass,Fintype.sum_prod_type,div_eq_mul_inv,← sum_mul,sum_cells v,
    sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem obs_center (v : ValidLeaf w b) : wt (obsMass w) (obsShift w)=0 := by
  let L := nKeys I X
  have hi : (Fintype.card I:ℝ)≠0 := by positivity
  have hn : L≠0 := key_pos.ne'
  have hh : L-1≠0 := by unfold L; linarith [key_two I X]
  let t := ((Fintype.card I:ℝ) * L * (L-1))⁻¹
  have eq (z : I × LiveCell w) :
      obsMass w z*obsShift w z=(nKeys I X*w (.inl z.1) z.2.1-cellMass w z.2.1)*t := by
    have hx := z.2.2.ne'
    unfold obsMass obsShift t L
    field_simp
  simp only [wt,eq,Fintype.sum_prod_type,← sum_mul,sum_sub_distrib,← mul_sum,
     live_sum v,sum_cells v]
  simp [mul_comm]

theorem obs_bound (v : ValidLeaf w b) (z : I × LiveCell w) :
    |obsShift w z|≤1 := by
  have h : 2≤nKeys I X := key_two _ _
  have p := z.2.2
  have u : w (.inl z.1) z.2.1 ≤ cellMass w z.2.1 :=
    le_add_of_le_of_nonneg (single_le_sum (s:=univ) (f:=fun j => w (.inl j) z.2.1)
      (fun _ _ => v.nn _ _) (mem_univ _)) (sum_nonneg fun _ _ => v.nn _ _)
  have l : 0≤nKeys I X := key_pos.le
  unfold obsShift
  rw [abs_div,abs_of_pos (mul_pos p (show 0<nKeys I X-1 by linarith)),
    div_le_iff₀ (mul_pos p (show 0<nKeys I X-1 by linarith)),one_mul,abs_le]
  constructor
  · nlinarith [mul_nonneg l (v.nn (.inl z.1) z.2.1)]
  · nlinarith [mul_le_mul_of_nonneg_left u l]

theorem no_shift_iff (v : ValidLeaf w b) :
    (∀ z, obsShift w z=0) ↔ NeutralLeaf w := by
  constructor
  · intro h i r
    by_cases p : 0<cellMass w r
    · have e := h (i,⟨r,p⟩)
      have nz : cellMass w r*(nKeys I X-1)≠0 :=
        (mul_pos p (by linarith [key_two I X])).ne'
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp e).resolve_right nz)
    have t (x) : w x r=0 := le_antisymm
      (le_of_not_gt fun u => p ((cell_active v r).mpr ⟨x,u⟩)) (v.nn x r)
    simp [t,cellMass]
  intro h z
  unfold obsShift nKeys
  rw [h,sub_self,zero_div]
end
end Suspension
