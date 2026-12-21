import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Response to a proposed test. Linear prices train the sensing law;
the decoder and the live action sets are held fixed in this minimization. -/
namespace Suspension
open Finset
open scoped Classical
noncomputable section
variable {X R : Type} [Fintype X] [Fintype R]

def scalarPrice (x h : ℝ) := 2*x*h-h^2

theorem price_gap (x h : ℝ) :
    x^2-scalarPrice x h = (x-h)^2 := by unfold scalarPrice;ring

def Reward (J : X → R → ℝ) (f : X → ℝ) (h : R → ℝ) :=
  ∑ r, ∑ x, J x r * scalarPrice (f x) (h r)

def Posterior (J : X → R → ℝ) (f : X → ℝ) (h : R → ℝ) :=
  ∀ r, (∑ x, J x r) * h r = ∑ x, J x r * f x

theorem reward_linear (a b : ℝ) (J K : X → R → ℝ) (f : X → ℝ) (h : R → ℝ) :
    Reward (fun x r => a*J x r+b*K x r) f h = a*Reward J f h+b*Reward K f h := by
  simp only [Reward,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro x _
  ring

theorem response_identity (J : X → R → ℝ) (f : X → ℝ) (h g : R → ℝ)
    (m : Posterior J f h) :
    (∑ r, (∑ x, J x r)*(h r)^2) - Reward J f g =
      ∑ r, (∑ x, J x r)*(h r-g r)^2 := by
  rw [Reward,← sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  have e : (∑ x, J x r * scalarPrice (f x) (g r)) =
      2*(∑ x, J x r*f x)*g r - (∑ x, J x r)*(g r)^2 := by
    simp only [mul_sum,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    unfold scalarPrice
    ring
  rw [e,← m r]
  ring

theorem best_response (J : X → R → ℝ) (f : X → ℝ) (h g : R → ℝ)
    (m : Posterior J f h) (nn : ∀ x r, 0 ≤ J x r) :
    Reward J f g ≤ Reward J f h := by
  have t := response_identity J f h h m
  simp only [sub_self,zero_pow (by decide : 2≠0),mul_zero,sum_const_zero,sub_eq_zero] at t
  rw [← t,← sub_nonneg,response_identity J f h g m]
  exact sum_nonneg fun r _ => mul_nonneg (sum_nonneg fun x _ => nn x r) (sq_nonneg _)

/-- Convexity in a channel and an exact supporting affine functional.
The same prior is part of each joint table. -/
def PriceCap (J : X → R → ℝ) (tests : Set (X → ℝ)) (c : ℝ) :=
  ∀ f ∈ tests, ∀ g : R → ℝ, Reward J f g ≤ c

theorem price_convex {J K : X → R → ℝ} {F : Set (X → ℝ)} {c d a b : ℝ}
    (j : PriceCap J F c) (k : PriceCap K F d) (ha : 0≤a) (hb : 0≤b) :
    PriceCap (fun x r => a*J x r+b*K x r) F (a*c+b*d) := by
  intro f e g
  rw [reward_linear]
  exact add_le_add (mul_le_mul_of_nonneg_left (j _ e _) ha)
    (mul_le_mul_of_nonneg_left (k _ e _) hb)

theorem price_cap_iff (J : X → R → ℝ) (F : Set (X → ℝ)) (c : ℝ)
    (nn : ∀ x r, 0 ≤ J x r) (p : (X → ℝ) → R → ℝ) (m : ∀ f, Posterior J f (p f)) :
    PriceCap J F c ↔ ∀ f ∈ F, (∑ r, (∑ x, J x r)*(p f r)^2) ≤ c := by
  have z (f) : (∑ r, (∑ x, J x r)*(p f r)^2) = Reward J f (p f) := by
    have t := response_identity J f (p f) (p f) (m f)
    simpa [sub_eq_zero] using t
  constructor
  · intro h f hf
    rw [z]
    exact h f hf _
  · intro h f hf g
    exact (best_response J f (p f) g (m f) nn).trans ((z f) ▸ h f hf)

end
end Suspension
