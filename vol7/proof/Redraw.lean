import Probes

/-! Hold the designated world fixed and redraw the controllers
independently. Exact variance decomposition and its conditional-bit
interpretation. All costs here are per scalar output coordinate. -/
namespace Suspension
noncomputable section
open Finset

variable {X Y : Type} [Fintype X] [Fintype Y]

def withinCost (p f : X → ℝ) (a : ℝ) := ∑ x,p x*(f x-a)^2

theorem within_expand {p f : X → ℝ} {a : ℝ}
    (p1 : ∑ x,p x=1) (pa : ∑ x,p x*f x=a) :
    withinCost p f a=(∑ x,p x*f x^2)-a^2 := by
  unfold withinCost
  have h : ∀ x, p x*(f x-a)^2=p x*f x^2-2*a*(p x*f x)+a^2*p x := by
    intro x
    ring
  simp_rw [h]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,p1,pa]
  ring

theorem redraw_cost {p f : X → ℝ} {q g : Y → ℝ} {a b : ℝ}
    (p1 : ∑ x,p x=1) (pa : ∑ x,p x*f x=a)
    (q1 : ∑ y,q y=1) (qb : ∑ y,q y*g y=b) :
    (∑ x,p x*∑ y,q y*(f x-g y)^2)=withinCost p f a+withinCost q g b+(a-b)^2 := by
  have h (x : X) : (∑ y,q y*(f x-g y)^2)=
      f x^2-2*f x*b+∑ y,q y*g y^2 := by
    have j : ∀ y, q y*(f x-g y)^2=f x^2*q y-(2*f x)*(q y*g y)+q y*g y^2 := by
      intro y
      ring
    simp_rw [j]
    rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,q1,qb,mul_one]
  simp_rw [h]
  have v (x : X) : p x*(f x^2-2*f x*b+∑ y,q y*g y^2)=
      p x*f x^2-2*b*(p x*f x)+p x*(∑ y,q y*g y^2) := by ring
  simp_rw [v]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,pa,p1,
    within_expand p1 pa,within_expand q1 qb]
  ring

theorem redraw_zero {p f : X → ℝ} {a : ℝ} (pn : ∀ x,0≤p x)
    (cost : withinCost p f a=0) (x : X) (h : 0<p x) : f x=a := by
  have z := (sum_eq_zero_iff_of_nonneg (s:=univ) (f:=fun y => p y*(f y-a)^2)
    (fun y _ => mul_nonneg (pn y) (sq_nonneg _))).mp cost x (mem_univ x)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left h.ne'))

theorem redraw_curvature (μ : Y → ℝ) (p : Y → X → ℝ) (f : X → ℝ)
    (norm : ∀ y, ∑ x, p y x=1) :
    (∑ y,μ y*withinCost (p y) f (∑ x,p y x*f x)) =
    (∑ y, μ y * ∑ x,p y x*f x^2) +
      deriv (deriv (tap μ (fun y => ∑ x,p y x*f x))) 0 := by
  have t := probe_energy μ p f
  unfold Energy at t
  simp_rw [fun y => within_expand (p:=p y) (f:=f) (norm y) rfl]
  simp_rw [mul_sub]
  rw [sum_sub_distrib,←t, sub_neg_eq_add]

end
end Suspension
