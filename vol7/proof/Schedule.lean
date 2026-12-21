import Exposure

/-! Three devices choosing clockwise with probabilities x, y, z,
independently conditional on a shared seed. A clipped sum yields the
necessary maximum atom bound. Two seed values attain that bound. -/
namespace Suspension
noncomputable section

theorem schedule_polynomial (x y z : ℝ) :
    (1 - (x*(1-y)+y*(1-z)+z*(1-x)))^2 -
      4*(x*(1-y))*(y*(1-z))*(z*(1-x)) =
    (x*y*z-(1-x)*(1-y)*(1-z))^2 := by ring

theorem cap_product {a b c h : ℝ} (pa : 0≤a) (a1 : a≤h) (b1 : b≤h) (c1 : c≤h) :
    h^2*(a+b+c-2*h) ≤ a*b*c := by
  have t₁ := mul_nonneg pa (mul_nonneg (sub_nonneg.mpr b1) (sub_nonneg.mpr c1))
  have t₂ := mul_nonneg (pa.trans a1) (mul_nonneg (sub_nonneg.mpr a1)
    (add_nonneg (sub_nonneg.mpr b1) (sub_nonneg.mpr c1)))
  linarith only [t₁,t₂]

theorem cap_three {a b c h : ℝ} (pa : 0≤a) (a1 : a≤h) (b1 : b≤h) (c1 : c≤h)
    (total : a+b+c≤1)
    (bound : 4*a*b*c≤(1-(a+b+c))^2) :
    a+b+c ≤ 2*h+(1-2*h)^2 := by
  by_contra! bad
  have s1 : 0 ≤ 1-(a+b+c) := sub_nonneg.mpr total
  have s2 : 1-(a+b+c) < 2*h*(1-2*h) := by linarith
  have s3 : (1-(a+b+c))^2 < (2*h*(1-2*h))^2 := by
    nlinarith only [s1,s2,mul_pos (sub_pos.mpr s2)
      (show 0<2*h*(1-2*h)+(1-(a+b+c)) by linarith only [s1,s2])]
  linarith only [bound,cap_product pa a1 b1 c1,s3,
    mul_le_mul_of_nonneg_left bad.le (sq_nonneg h)]

theorem capped_agreement {x y z h : ℝ}
    (px : 0≤x) (py : 0≤y) (pz : 0≤z) (ux : x≤1) (uy : y≤1) (uz : z≤1)
    (ph : 0≤h) :
    min (x*(1-y)) h + min (y*(1-z)) h + min (z*(1-x)) h ≤ 2*h+(1-2*h)^2 := by
  have fx := mul_nonneg px (sub_nonneg.mpr uy)
  have fy := mul_nonneg py (sub_nonneg.mpr uz)
  have fz := mul_nonneg pz (sub_nonneg.mpr ux)
  have su : x*(1-y)+y*(1-z)+z*(1-x) ≤ 1 := by
    linarith only [mul_nonneg (mul_nonneg px py) pz,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr ux) (sub_nonneg.mpr uy)) (sub_nonneg.mpr uz)]
  have ss := add_le_add (add_le_add (min_le_left (x*(1-y)) h) (min_le_left (y*(1-z)) h))
    (min_le_left (z*(1-x)) h)
  apply cap_three (le_min fx ph) (min_le_right _ _) (min_le_right _ _)
    (min_le_right _ _) (ss.trans su)
  have ww := mul_le_mul (mul_le_mul (min_le_left (x*(1-y)) h) (min_le_left (y*(1-z)) h)
      (le_min fy ph) fx) (min_le_left (z*(1-x)) h) (le_min fz ph) (mul_nonneg fx fy)
  have vv := mul_self_le_mul_self (sub_nonneg.mpr su) (sub_le_sub_left ss 1)
  linarith only [ww,vv,schedule_polynomial x y z,sq_nonneg (x*y*z-(1-x)*(1-y)*(1-z))]

theorem after_cap {a h u r : ℝ} (pr : 0≤r)
    (hit : a*h ≤ a*u+r) : a*h ≤ a*min u h + r := by
  rcases le_total u h with p|p
  · rwa [min_eq_left p]
  rw [min_eq_right p]
  exact le_add_of_nonneg_right pr

theorem seed_atom {x y z a h u v w : ℝ}
    (px : 0≤x) (py : 0≤y) (pz : 0≤z) (ux : x≤1) (uy : y≤1) (uz : z≤1)
    (ph : 0≤h) (pa : 0≤a)
    (pu : 0≤u) (pv : 0≤v) (pw : 0≤w) (mass : u+v+w≤1-a)
    (edge₁ : a*h≤a*(x*(1-y))+u) (edge₂ : a*h≤a*(y*(1-z))+v)
    (edge₃ : a*h≤a*(z*(1-x))+w) : a*(5*(a*h)-1)≤4*(a*h)^2 := by
  have k := capped_agreement px py pz ux uy uz ph
  have l : 5*(a*h)-1 ≤ 4*a*h^2 := by
    linarith only [after_cap pu edge₁,after_cap pv edge₂,after_cap pw edge₃,
      mass,mul_le_mul_of_nonneg_left k pa]
  linarith only [mul_le_mul_of_nonneg_left l pa]

theorem two_seed_witness {t a h : ℝ} (pa : 0<a)
    (hit : t=a*h) (at_bound : a*(5*t-1)=4*t^2) :
    a*((2*h)*(1-1/2))=t ∧ a*((1/2)*(1-(1-2*h)))=t ∧
    a*((1-2*h)*(1-2*h))+(1-a)=t := by
  subst t
  refine ⟨by ring,by ring,?_⟩
  apply mul_left_cancel₀ pa.ne'
  linarith only [at_bound]

end
end Suspension
