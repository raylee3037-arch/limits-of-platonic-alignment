import Prices
import Routes
import Mathlib.Tactic.LinearCombination
/-! Endogenous targets and a one-cut decision. The semidefinite test is
written as its scalar quadratic forms, including zero-mass columns. -/
namespace Suspension
noncomputable section
open Finset
open scoped Classical
variable {Ω R A Z : Type}

/-- The unknown common plane induces a partition of physical events.
An overlap of observations on either side forbids a separation. -/
theorem target_readable {B D : Type} [Nonempty A] [Nonempty B]
    (left : Ω → A → R) (right : Ω → B → D) (f : R → Z) (g : D → Z)
    (same : ∀ w i j, f (left w i)=g (right w j)) :
    ∃ H : Ω → Z,
      (∀ w i, f (left w i)=H w) ∧ (∀ w j, g (right w j)=H w) ∧
      (∀ u v i j, left u i=left v j → H u=H v) ∧
      (∀ u v i j, right u i=right v j → H u=H v) := by
  obtain ⟨H,a,b⟩ := common_factor (fun w i => f (left w i)) (fun w j => g (right w j)) same
  exact ⟨H,a,b,fun u v i j h => (a u i).symm.trans ((congrArg f h).trans (a v j)),
    fun u v i j h => (b u i).symm.trans ((congrArg g h).trans (b v j))⟩

theorem common_coarse {M N : Type} (policy : M → N) (score : N → ℝ)
    (H : M) (opt : ∀ n, score n≤score (policy H))
    (claim : N → Prop) (all : ∀ n, score (policy H)≤score n → claim n) :
    (∀ m, score (policy m)≤score (policy H)) ∧
      (∀ m, (∀ y, score (policy y)≤score (policy m)) → claim (policy m)) :=
  ⟨fun m => opt (policy m),fun m h => all (policy m) (h H)⟩

variable [Fintype R]

def formTest (d v : R → ℝ) (budget : ℝ) :=
    ∀ f : R → ℝ, 0≤budget + 2*(∑ r, v r*f r) + ∑ r, d r*(f r)^2

theorem release_squares (d v M f : R → ℝ) (link : ∀ r, v r=d r*M r) :
    2*(∑ r, v r*f r)+(∑ r, d r*(f r)^2)=
       (∑ r, d r*(f r+M r)^2)-∑ r, d r*(M r)^2 := by
  rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  rw [link]
  ring

theorem release_form_iff (d v M : R → ℝ) (nn : ∀ r, 0≤d r)
    (link : ∀ r, v r=d r*M r) (budget : ℝ) :
    formTest d v budget ↔ (∑ r, d r*(M r)^2)≤budget := by
  constructor
  · intro h
    have a := h (fun r => -M r)
    rw [add_assoc,release_squares _ _ _ _ link] at a
    simp at a
    linarith
  intro h f
  rw [add_assoc,release_squares _ _ _ _ link]
  linarith [sum_nonneg (s:=univ) fun r _ => mul_nonneg (nn r) (sq_nonneg (f r+M r))]

theorem public_mixture {d v D V : R → ℝ} {x y a b : ℝ}
    (g : formTest d v x) (h : formTest D V y) (na : 0≤a) (nb : 0≤b) :
    formTest (fun r => a*d r+b*D r) (fun r => a*v r+b*V r) (a*x+b*y) := by
  intro f
  simp only [add_mul,mul_assoc,sum_add_distrib,←mul_sum]
  linear_combination a*g f + b*h f
end
end Suspension
