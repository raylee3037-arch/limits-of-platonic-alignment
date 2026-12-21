import ProbeBudget
import Extensions
import Mathlib.Data.Fintype.Sigma

/-! One training law on the disjoint union of all active probe leaves.
The learned frame may depend on the entire record. The calibration is
shared across the leaves. The curvature test uses an additional bit. -/
namespace Suspension
noncomputable section
open Finset Align Approx Platonic
open scoped Classical

variable {n p e b : ℕ}

abbrev Node (c : Fin n → Fin (2^p)) := {r // 0<groupSize c r}
abbrev Keys (n k : ℕ) := Fin k ⊕ Fin (n+1-k)
abbrev Codes (c : Fin n → Fin (2^p)) (e : ℕ) :=
  (r : Node c) → Keys n (groupSize c r.val) → Fin e → ℝ

variable {c : Fin n → Fin (2^p)}
abbrev Batch (w : Codes c e) :=
  (r : Node c) × (Fin (groupSize c r.val) × LiveCell (w r))

def branchMass (c : Fin n → Fin (2^p)) (r : Node c) : ℝ :=
  (groupSize c r.val:ℝ)/n
def batchMass (w : Codes c e) (z : Batch w) := branchMass c z.1 * obsMass (w z.1) z.2
def batchShift (w : Codes c e) (z : Batch w) := obsShift (w z.1) z.2
def TrainsTogether (w : Codes c e) :=
  GoodFeedback (batchMass w) (batchShift w) (1/8) (1/32) (√2/48)

theorem branch_sum (hn : 0<n) (c : Fin n → Fin (2^p)) :
    ∑ r, branchMass c r=1 := by
  let s := univ.filter fun r => 0<groupSize c r
  have h : (∑ r ∈ s, groupSize c r)=∑ r : Node c, groupSize c r.val :=
    sum_subtype s (by simp [s]) (groupSize c)
  have eq : (∑ r ∈ s, groupSize c r)=n := by
    refine Eq.trans ?_ (group_total c)
    apply sum_subset (subset_univ _)
    intro r _ k
    exact Nat.eq_zero_of_le_zero (not_lt.mp fun a => k (mem_filter.mpr ⟨mem_univ _,a⟩))
  simp only [branchMass,div_eq_mul_inv,← sum_mul,← Nat.cast_sum,← h,eq]
  exact mul_inv_cancel₀ (by positivity)

theorem branch_types (r : Node c) :
    Nonempty (Fin (groupSize c r.val)) ∧ Nonempty (Fin (n+1-groupSize c r.val)) :=
  ⟨⟨⟨0,r.2⟩⟩,⟨⟨0,by have h := group_bound c r.val; omega⟩⟩⟩

variable {w : Codes c e}

theorem batch_pos (hn : 0<n) (z : Batch w) : 0<batchMass w z := by
  obtain ⟨h,g⟩ := branch_types z.1
  have t : 0<branchMass c z.1 :=
    div_pos (by exact_mod_cast z.1.2) (by positivity)
  exact mul_pos t (obs_pos z.2)

theorem batch_total (hn : 0<n) (v : ∀ r, ValidLeaf (w r) b) :
    ∑ z, batchMass w z=1 := by
  rw [Fintype.sum_sigma,← branch_sum hn c]
  apply sum_congr rfl
  intro r _
  obtain ⟨h,g⟩ := branch_types r
  simp only [batchMass,← mul_sum,sum_obs (v r),mul_one]

theorem batch_center (v : ∀ r, ValidLeaf (w r) b) :
    wt (batchMass w) (batchShift w)=0 := by
  rw [wt,Fintype.sum_sigma]
  apply sum_eq_zero
  intro r _
  obtain ⟨h,g⟩ := branch_types r
  have a := obs_center (v r)
  unfold wt at a
  simp only [batchMass,batchShift,mul_assoc,← mul_sum,a,mul_zero]

theorem batch_bound (v : ∀ r, ValidLeaf (w r) b) (z : Batch w) :
    |batchShift w z|≤1 := by
  obtain ⟨h,g⟩ := branch_types z.1
  exact obs_bound (v z.1) z.2

theorem batch_exact (hn : 0<n) (v : ∀ r, ValidLeaf (w r) b) :
    TrainsTogether w ↔ ∀ z, batchShift w z=0 := by
  refine feedback_iff (batch_pos hn) (batch_total hn v) (batch_center v) (by norm_num)
    (by positivity) (by norm_num) ?_
  intro x y
  simp only [recordPairs,coupledPairs,phasePairs,Function.comp_apply,← mul_add]
  exact (mul_pos (mul_pos (mul_pos (sixth_pos x.1) (batch_pos hn x.2))
    (mul_pos (sixth_pos y.1) (batch_pos hn y.2)))
    (mixed_positive x.1 y.1 (batch_bound v x.2) (batch_bound v y.2))).le

theorem batch_curvature (hn : 0<n) (v : ∀ r, ValidLeaf (w r) b) :
    TrainsTogether w ↔ curvature (batchMass w) (batchShift w)=0 := by
  rw [batch_exact hn v,curvature_value]
  constructor
  · intro t
    simp [t]
  intro h z
  exact quad_zero (batch_pos hn) (batchShift w) h z

theorem together_iff (hn : 0<n) (v : ∀ r, ValidLeaf (w r) b) :
    TrainsTogether w ↔ ∀ r, LeafAligned (w r) := by
  rw [batch_exact hn v]
  constructor
  · intro a r
    obtain ⟨h,g⟩ := branch_types r
    exact (actuator_exact (v r)).mpr ((no_shift_iff (v r)).mp fun z => a ⟨r,z⟩)
  intro a z
  obtain ⟨h,g⟩ := branch_types z.1
  exact (no_shift_iff (v z.1)).mpr ((actuator_exact (v z.1)).mp (a z.1)) z.2

theorem active_minimum (hn : 0<n) (he : 0<e) :
    (∃ (c : Fin n → Fin (2^p)) (w : Codes c e),
       (∀ r, ValidLeaf (w r) b) ∧ TrainsTogether w) ↔ minPrivate n p e≤b := by
  rw [← probe_success_iff hn he]
  constructor
  · rintro ⟨c,w,v,t⟩
    exact ⟨c,fun r h => ⟨w ⟨r,h⟩,v _,(together_iff hn v).mp t _⟩⟩
  rintro ⟨c,a⟩
  choose u v t using fun r : Node c => a r.val r.2
  exact ⟨c,u,v,(together_iff hn v).mpr t⟩
end
end Suspension
