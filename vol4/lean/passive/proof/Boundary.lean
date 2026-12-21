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

/-! Invert the three-port scalar test for the missing pair correlation. -/

def GoodEdge (u v w : ℝ) : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
  0 ≤ a^2 + b^2 + c^2 - 2*u*a*b - 2*v*b*c + 2*w*a*c

theorem edge_scaled (r s x t : ℝ) (ht : t < 1) :
    (∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      t*(a+b+c)^2 ≤ a^2+b^2+c^2+2*r*a*b+2*s*b*c+2*x*a*c) ↔
    GoodEdge ((t-r)/(1-t)) ((t-s)/(1-t)) ((x-t)/(1-t)) := by
  have h : 0 < 1-t := by linarith
  unfold GoodEdge
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun c =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  field_simp
  constructor <;> intro e <;> linarith

theorem edge_pairs {u v w : ℝ} (h : GoodEdge u v w) :
    u ≤ 1 ∧ v ≤ 1 ∧ -1 ≤ w := by
  refine ⟨?_,?_,?_⟩ <;> linarith [h 1 1 0 (by norm_num) (by norm_num) le_rfl,
    h 0 1 1 le_rfl (by norm_num) (by norm_num),h 1 0 1 (by norm_num) le_rfl (by norm_num)]

theorem edge_inactive {u v w : ℝ} (hu : u^2 ≤ 1) (h : u+v ≤ 0) :
    GoodEdge u v w ↔ -1 ≤ w := by
  refine ⟨fun e => (edge_pairs e).2.2, ?_⟩
  intro hw a b c ha hb hc
  have eq : a^2 + b^2 + c^2 - 2*u*a*b - 2*v*b*c + 2*w*a*c =
      (a-c-u*b)^2 + (1-u^2)*b^2 + 2*(w+1)*a*c + 2*(-(u+v))*b*c := by ring
  rw [eq]
  have t : 0 ≤ 1-u^2 := by linarith
  have p : 0 ≤ w+1 := by linarith
  have q : 0 ≤ -(u+v) := by linarith
  positivity

theorem edge_expand {u v U V : ℝ} (hu : U^2=1-u^2) (hv : V^2=1-v^2)
    (a b c w : ℝ) :
    a^2 + b^2 + c^2 - 2*u*a*b - 2*v*b*c + 2*w*a*c =
      (b-u*a-v*c)^2 + (U*a-V*c)^2 + 2*(w-u*v+U*V)*a*c := by
  nlinarith only [congrArg (fun x : ℝ => x*a^2) hu, congrArg (fun y : ℝ => y*c^2) hv]

theorem tangent_positive {u v U V : ℝ} (hu : U^2=1-u^2) (hv : V^2=1-v^2)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (h : 0 < u+v) : 0 ≤ u*V+v*U := by
  have e : (u*V)^2-(v*U)^2=(u-v)*(u+v) := by
    nlinarith only [congrArg (fun x : ℝ => v^2*x) hu,congrArg (fun y : ℝ => u^2*y) hv]
  rcases le_total v u with h1|h1
  · have a : 0 ≤ u := by linarith
    have c := mul_nonneg (sub_nonneg.mpr h1) h.le
    nlinarith [mul_nonneg a hV, sq_nonneg (u*V+v*U)]
  · have a : 0 ≤ v := by linarith
    have c := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) h.le
    nlinarith [mul_nonneg a hU, sq_nonneg (u*V+v*U)]

theorem edge_swap {u v w : ℝ} (h : GoodEdge u v w) : GoodEdge v u w := by
  intro a b c ha hb hc
  linarith [h c b a hc hb ha]

theorem edge_endpoint {v w : ℝ} (hv : v^2 ≤ 1) (h : GoodEdge 1 v w) :
    v ≤ w := by
  by_contra! hw
  have pos : 0 < v-w := by linarith
  have big : 1 ≤ 1+1/(v-w) := le_add_of_nonneg_right (by positivity)
  have hp : -1 ≤ v := by nlinarith
  let a := 1+1/(v-w)
  have test := h a (a+v) 1 (by unfold a;linarith) (by unfold a;linarith) (by norm_num)
  have e : (a-1)*(v-w)=1 := by
    unfold a
    field_simp
    ring
  nlinarith [sq_nonneg v]

theorem edge_active {u v w U V : ℝ} (hu : U^2=1-u^2) (hv : V^2=1-v^2)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (h : 0 < u+v) :
    GoodEdge u v w ↔ u*v-U*V ≤ w := by
  constructor
  · intro good
    rcases hU.eq_or_lt with e|p
    · have v2 : v^2 ≤ 1 := by nlinarith
      have u1 : u=1 := by
        have m : (u-1)*(u+1)=0 := by rw [← e] at hu; nlinarith
        rcases mul_eq_zero.mp m with h1|h1
        · linarith
        · have : v ≤ 1 := by nlinarith
          linarith
      rw [← e,u1,one_mul,zero_mul,sub_zero]
      rw [u1] at good
      exact edge_endpoint v2 good
    rcases hV.eq_or_lt with e|q
    · have u2 : u^2 ≤ 1 := by nlinarith
      have v1 : v=1 := by
        have m : (v-1)*(v+1)=0 := by rw [← e] at hv; nlinarith
        rcases mul_eq_zero.mp m with h1|h1
        · linarith
        · have : u ≤ 1 := by nlinarith
          linarith
      rw [← e,v1,mul_one,mul_zero,sub_zero]
      rw [v1] at good
      exact edge_endpoint u2 (edge_swap good)
    have t := good V (u*V+v*U) U hV (tangent_positive hu hv hU hV h) hU
    rw [edge_expand hu hv] at t
    have f : 0 ≤ (w-u*v+U*V)*(V*U) := by
      rw [show u*V+v*U-u*V-v*U=0 by ring,show U*V-V*U=0 by ring] at t
      linarith
    have a := nonneg_of_mul_nonneg_left f (mul_pos q p)
    linarith
  · intro t a b c ha _ hc
    rw [edge_expand hu hv]
    have hq : 0 ≤ w-u*v+U*V := by linarith
    positivity

theorem missing_cutoff {u v w : ℝ} (hu : u^2 ≤ 1) (hv : v^2 ≤ 1) :
    GoodEdge u v w ↔
      (if u+v ≤ 0 then -1 else u*v-Real.sqrt (1-u^2)*Real.sqrt (1-v^2)) ≤ w := by
  split
  · next h => exact edge_inactive hu h
  · next h =>
      exact edge_active (u:=u) (v:=v) (w:=w) (Real.sq_sqrt (sub_nonneg.mpr hu))
        (Real.sq_sqrt (sub_nonneg.mpr hv)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        (lt_of_not_ge h)

#print axioms edge_scaled
#print axioms edge_pairs
#print axioms edge_inactive
#print axioms edge_expand
#print axioms tangent_positive
#print axioms edge_swap
#print axioms edge_endpoint
#print axioms edge_active
#print axioms missing_cutoff

end
end PhysicalID
