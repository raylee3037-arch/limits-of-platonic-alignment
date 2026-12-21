import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Per-frame and edge inequalities for the coupled device. Energies
V and J below are squared Frobenius norms. The scalar h is a sum of
column score deficits in the units of the relevant powered operator. -/
namespace Suspension
noncomputable section

theorem device_square {B K L L₁ t₁ t₂ c s j v e δ u a q : ℝ}
    (link : B=(t₁-K+s)*c) (lift : s=(t₁-K+s)*c^2)
    (ratio : t₁-t₂=L₁-L) (res : e=u-2*c*q+c^2*a)
    (law : δ=s+(t₂-K)*u+t₂*(j+v)+(L₁-L)*(1-a)-2*B*q) :
    δ=t₂*(j+v)+(t₁-K+s)*e+(L₁-L+s)*(1-a-u) := by
  linear_combination law - (t₁-K+s)*res - 2*q*link + a*lift - u*ratio

theorem corrected_loss {t₁ t₂ K s L L₁ e δ r j v : ℝ}
    (ratio : t₁-t₂=L₁-L) (phase : 0≤L₁-L+s) (rows : 0≤r+e)
    (law : δ=t₂*(j+v)+(t₁-K+s)*e+(L₁-L+s)*r) :
    t₂*(j+v)+(t₂-K)*e≤δ := by
  linarith [mul_nonneg phase rows,congrArg (fun v : ℝ => v*e) ratio]

theorem dual_pair {q δ₁ δ₂ h h₁ h₂ t k x₁ x₂ s e₁ e₂ v₁ v₂ j₁ j₂ d g : ℝ}
    (q0 : 0≤q) (gap : 3/4≤q*(t-k)) (large : 1≤q*t)
    (ne : 0≤e₁+e₂) (nv : 0≤v₁+v₂) (nj : 0≤j₁+j₂) (sumj : 0≤j₁+j₂+2*d)
    (loss₁ : h₁≤h) (loss₂ : h₂≤h)
    (c₁ : t*(j₁+v₁)+(t-k)*e₁≤δ₁)
    (c₂ : t*(j₂+v₂)+(t-k)*e₂≤δ₂)
    (s₁ : q*δ₁=q*h₁-x₁+q*s) (s₂ : q*δ₂=q*h₂-x₂+q*s)
    (roots : g≤3/8*(2*(e₁+e₂+v₁+v₂)+(j₁+j₂+2*d))) :
    (x₁+x₂+g)/2-d≤q*(h+s) := by
  have cost : 3/4*(e₁+e₂)+(v₁+v₂)+(j₁+j₂) ≤ q*(δ₁+δ₂) := by
    linear_combination (e₁+e₂)*gap + (v₁+v₂)*large + (j₁+j₂)*large + q*c₁ + q*c₂
  linear_combination cost/2 + roots/2 + q/2*loss₁ + q/2*loss₂ +
    s₁/2 + s₂/2 + (1/8)*nv + (5/16)*sumj

theorem supporting_value {q l g s σ x j h : ℝ} (split : l+g*j=h)
    (stationary : x-q*l=q*(s-σ)) (slack : (q*g-2)*j=0) :
    x+2*j=q*(h+s-σ) := by
  linear_combination stationary + q*split - slack

theorem budget_harder {x y z j : ℝ} (x0 : 0≤x) (z0 : 0≤z)
    (a : y^2≤x^2) (b : z^2≤x^2) :
    1-x^2+2*j≤1-y*z+2*j := by
  have s : y≤x := by nlinarith
  have t : z≤x := by nlinarith
  nlinarith [mul_le_mul s t z0 x0]
end
end Suspension
