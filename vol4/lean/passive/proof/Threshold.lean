import Orbit
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace PhysicalID
noncomputable section
open Finset
open scoped Classical InnerProductSpace

/-! Exact finite threshold geometry. The ordered Markov Gram identity is
⟪x,y⟫ = q ⟪z,y⟫ for every preceding y, with z the old last response.
A half unit of weight is reserved on z so it can absorb the next update. -/
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

structure ChainCert (S : Set X) (z p : X) (k : ℝ) : Prop where
  last : z ∈ S
  level : ∀ y ∈ S, ⟪p,y⟫_ℝ = 1
  dual : ∀ (u : X) (r : ℝ), (∀ y ∈ S, r ≤ ⟪u,y⟫_ℝ) →
    k*r + (⟪u,z⟫_ℝ - r)/2 ≤ ⟪u,p⟫_ℝ

theorem chain_start (x : X) (h : ‖x‖ = 1) : ChainCert {x} x x 1 := by
  refine ⟨rfl, ?_, ?_⟩
  · rintro y (rfl : y=x)
    rw [real_inner_self_eq_norm_sq,h,one_pow]
  · intro u r hu
    linarith [hu x rfl]

theorem chain_pair {S : Set X} {z p : X} {k : ℝ} (h : ChainCert S z p k)
    (u : X) (t : ℝ) (hu : ∀ y ∈ S, ⟪u,y⟫_ℝ=t) : ⟪u,p⟫_ℝ = k*t := by
  have h1 := h.dual u t (fun y hy => (hu y hy).ge)
  have h2 := h.dual (-u) (-t) (by
    intro y hy
    rw [inner_neg_left,hu y hy])
  rw [inner_neg_left,inner_neg_left,hu z h.last] at h2
  rw [hu z h.last] at h1
  linarith

theorem chain_step {S : Set X} {z p x : X} {k q : ℝ}
    (h : ChainCert S z p k) (hlast : ⟪z,z⟫_ℝ = 1) (hx : ‖x‖ = 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (row : ∀ y ∈ S, ⟪x,y⟫_ℝ = q * ⟪z,y⟫_ℝ) :
    ChainCert (insert x S) x (p + (1+q)⁻¹ • (x - q • z)) (k+(1-q)/(1+q)) := by
  have pos : 0 < 1+q := by linarith
  have hp : ⟪x,p⟫_ℝ = q := by
    have t := chain_pair h (x-q • z) 0 (by
      intro y hy
      rw [inner_sub_left, real_inner_smul_left, row y hy, sub_self])
    rw [inner_sub_left, real_inner_smul_left, real_inner_comm p z,h.level z h.last] at t
    linarith
  have hxz := row z h.last
  have hz : ⟪x,z⟫_ℝ = q := by rw [hxz,hlast,mul_one]
  refine ⟨Set.mem_insert _ _,?_,?_⟩
  · intro y hy
    rw [inner_add_left, real_inner_smul_left, inner_sub_left, real_inner_smul_left]
    rcases Set.mem_insert_iff.mp hy with heq|hys
    · subst y
      rw [real_inner_comm x p,hp,real_inner_self_eq_norm_sq,hx,real_inner_comm x z,hz]
      field_simp
      ring
    · rw [h.level y hys, row y hys, sub_self,mul_zero,add_zero]
  · intro u r hu
    have old := h.dual u r (fun y hy => hu y (Set.mem_insert_of_mem _ hy))
    have onz := hu z (Set.mem_insert_of_mem _ h.last)
    have onx := hu x (Set.mem_insert _ _)
    rw [inner_add_right,real_inner_smul_right,inner_sub_right,real_inner_smul_right]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left old pos.le,
      mul_nonneg (sub_nonneg.mpr hq1)
        (add_nonneg (sub_nonneg.mpr onz) (sub_nonneg.mpr onx))]

theorem chain_criterion {S : Set X} {z p : X} {k r : ℝ}
    (h : ChainCert S z p k) (hr : 0 < r) :
    ResponseFits S r ↔ k*r^2 ≤ 1 := by
  have eq : ‖p‖ ^ 2 = k := by
    simpa only [real_inner_self_eq_norm_sq, mul_one] using chain_pair h p 1 h.level
  have pne : p ≠ 0 := by
    intro hp
    have bad := h.level z h.last
    rw [hp,inner_zero_left] at bad
    exact zero_ne_one bad
  have pos := norm_pos_iff.mpr pne
  constructor
  · rintro ⟨u,hu,a⟩
    have ha := h.dual u r a
    have b := (le_abs_self _).trans (abs_real_inner_le_norm u p)
    rw [hu,one_mul] at b
    have c : ‖p‖*r ≤ 1 := by
      apply le_of_mul_le_mul_left _ pos
      nlinarith [a z h.last]
    rw [← eq, ← mul_pow]
    simpa only [one_pow] using pow_le_pow_left₀ (by positivity) c 2
  · intro a
    rw [← eq, ← mul_pow] at a
    refine ⟨_,scaled_unit pos,fun y hy => ?_⟩
    rw [real_inner_smul_left,h.level y hy,mul_one,← one_div,le_div_iff₀ pos]
    nlinarith [show 0 < ‖p‖ * r by positivity]

#print axioms chain_start
#print axioms chain_pair
#print axioms chain_step
#print axioms chain_criterion

end
end PhysicalID
