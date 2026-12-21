import Coupling
/-! Residual test with a nonzero cross coupling to a private signal.
Directly compare all white two-column fits of the original pair loss. -/
namespace Suspension
noncomputable section
open Finset Align Approx Platonic
open scoped InnerProductSpace
variable {X : Type} [Fintype X] {p : X → ℝ} {H : X → Vec 2} {d : X → ℝ}

theorem improve_tilt {l k a q s t : ℝ} (pos : 0<l) (coupled : 0<a) (nn : 0≤k)
    (active : 0<q) (unit : s^2*(1+t^2*q)=1) (angle : t=a/l) :
    2*l < (l*((s*(1+t*0))^2+(s*(0+t*0))^2) +
       k*(s*(0+t*q))^2 + 2*a*(s*(1+t*0))*(s*(0+t*q))) + l := by
  have lt : l*t=a := by rw [angle,mul_div_cancel₀ _ pos.ne']
  have tp : 0<t := angle.symm ▸ (div_pos coupled pos)
  have ss : 0<s^2 := by
    refine lt_of_le_of_ne (sq_nonneg _) ?_
    intro e
    rw [← e,zero_mul] at unit
    norm_num at unit
  have hh : 0 < a*t*s^2*q + k*(s*(t*q))^2 :=
    add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg nn (sq_nonneg _))
  linear_combination hh - l*unit + (t*s^2*q)*lt

theorem residual_improves {l k a : ℝ} (pos : 0<l) (coupled : 0<a) (nn : 0≤k)
    (hw : White p H) (cen : wt p d=0)
    (ort : ∀ i, jointInner p d (atCol H i)=0) (active : 0<quad p d) :
    ∃ f : X → Vec 2, White p f ∧ 2*l < jointGain (coupledPairs p H d l k a) f := by
  let t := a/l
  let s := (√(1+t^2*quad p d))⁻¹
  have u : s^2*(1+t^2*quad p d)=1 := by
    have hn : 0<1+t^2*quad p d := by positivity
    rw [show s=(√(1+t^2*quad p d))⁻¹ from rfl,inv_pow,Real.sq_sqrt hn.le,
      inv_mul_cancel₀ hn.ne']
  have wf := lean_white hw cen ort u
  refine ⟨leanToward H d s t,wf,?_⟩
  have e1 : tableScore (coupledPairs p H d l k a) (atCol H 1)=l := by
    simp [mixed_score,(phase_attains hw l).2,ji_comm p (atCol H 1) d,ort]
  rw [jointGain,Fin.sum_univ_two,lean_one,e1,mixed_score,
    two_phase_score p H l _ (white_scalar wf 0).1,lean_zero]
  simp only [ji_lin,ji_white hw,ji_comm p (atCol H 0) d,ort,ji_self p d]
  norm_num
  simpa using improve_tilt (s:=s) pos coupled nn active u (show t=a/l from rfl)

theorem residual_necessary {l k a : ℝ} (pos : 0<l) (coupled : 0<a) (nn : 0≤k)
    (hp : ∀ x, 0<p x) (hw : White p H) (cen : wt p d=0)
    (ort : ∀ i, jointInner p d (atCol H i)=0)
    (law : PositivePairs p (coupledPairs p H d l k a))
    {f : X → Vec 2} (fit : FitsLoss p (coupledPairs p H d l k a) f)
    (pure : ∀ i, jointInner p (atCol f i) d=0) : ∀ x, d x=0 := by
  by_contra h
  have q : 0<quad p d := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => mul_nonneg (hp i).le (sq_nonneg _)) ?_
    exact fun e => h (quad_zero hp _ e.symm)
  obtain ⟨g,wg,hg⟩ := residual_improves pos coupled nn hw cen ort q
  have c := fit.2 g wg
  rw [loss_versus_gain law fit.1,loss_versus_gain law wg] at c
  have eq : jointGain (coupledPairs p H d l k a) f=jointGain (phasePairs p H l) f := by
    simp [jointGain,mixed_score,pure]
  rw [eq] at c
  have b := gain_cap (phase_cap hp hw pos).1 fit.1
  norm_num at b
  linarith

theorem residual_zero_iff {l k a : ℝ} (pos : 0<l) (coupled : 0<a) (nn : 0≤k)
    (hp : ∀ x, 0<p x) (hw : White p H) (cen : wt p d=0)
    (ort : ∀ i, jointInner p d (atCol H i)=0)
    (law : PositivePairs p (coupledPairs p H d l k a)) :
    (∃ f : X → Vec 2, FitsLoss p (coupledPairs p H d l k a) f ∧
      ∀ i, jointInner p (atCol f i) d=0) ↔
    (∀ x, d x=0) := by
  constructor
  · rintro ⟨f,w,g⟩
    exact residual_necessary pos coupled nn hp hw cen ort law w g
  intro h
  have e : coupledPairs p H d l k a=phasePairs p H l := by
    funext x y
    simp [coupledPairs,h]
  rw [e] at law ⊢
  exact ⟨H,(best_iff_reaches law (phase_cap hp hw pos).1 (phase_attains hw l) H).mpr
    (phase_attains hw l),fun i => by simp [jointInner,h]⟩

theorem residual_all {l k a : ℝ} (hp : ∀ x, 0<p x) (hw : White p H)
    (pos : 0<l) (law : PositivePairs p (coupledPairs p H d l k a))
    (h : ∀ x, d x=0) {f : X → Vec 2}
    (fit : FitsLoss p (coupledPairs p H d l k a) f) : Rotates f H := by
  have e : coupledPairs p H d l k a=phasePairs p H l := by
    funext x y
    simp [coupledPairs,h]
  rw [e] at law fit
  have t := (best_iff_reaches law (phase_cap hp hw pos).1 (phase_attains hw l) f).mp fit
  apply white_representation hw fit.1
  intro i
  have q := white_scalar fit.1 i
  exact (phase_cap hp hw pos).2 (atCol f i) q.1 (by rw [t.2,q.2,mul_one])
end
end Suspension
