import DelayedCell
import Mathlib.Analysis.Convex.Deriv

/-! The scalar edge bound from a positive-curvature tangent.
All logarithms and all multipliers in this file use nats. -/
namespace Suspension
open Real Set Filter Finset
open scoped Topology
noncomputable section

def billGap (u v k g x : ℝ) := binEntropy x - g*delayTest u v k x (1-x)
def billGrad (u v k g x : ℝ) :=
  log (1-x)-log x-g*(2*k*(u-v)-2*(u*x-v*(1-x))*(u+v))

theorem gap_grad (u v k g : ℝ) {x : ℝ} (lo : 0<x) (hi : x<1) :
    HasDerivAt (billGap u v k g) (billGrad u v k g x) x := by
  have a := (hasDerivAt_id' x).const_mul u
  have b := ((hasDerivAt_id' x).const_sub 1).const_mul v
  have d := (((a.add b).const_mul (2*k)).sub_const (k^2)).sub ((a.sub b).pow 2)
  convert (hasDerivAt_binEntropy lo.ne' hi.ne).sub (d.const_mul g) using 1
  · rfl
  unfold billGrad
  simp only [Pi.sub_apply]
  ring

theorem gap_hess (u v k g : ℝ) {x : ℝ} (lo : 0<x) (hi : x<1) :
    HasDerivAt (deriv (billGap u v k g)) (2*g*(u+v)^2-1/(x*(1-x))) x := by
  have eq : deriv (billGap u v k g) =ᶠ[𝓝 x] billGrad u v k g := by
    filter_upwards [Ioo_mem_nhds lo hi] with y hy
    exact (gap_grad _ _ _ _ hy.1 hy.2).deriv
  have i := hasDerivAt_id' x
  have m := i.const_sub 1
  have s : 0<1-x := by linarith
  have f := (((((i.const_mul u).sub (m.const_mul v)).const_mul 2).mul_const (u+v)).const_sub
    (2*k*(u-v))).const_mul g
  have h : HasDerivAt (billGrad u v k g) (2*g*(u+v)^2-1/(x*(1-x))) x := by
    convert ((m.log s.ne').sub (i.log lo.ne')).sub f using 1
    · rfl
    field_simp
    ring
  exact h.congr_of_eventuallyEq eq

theorem chord_nonneg {f : ℝ → ℝ} {a b x : ℝ}
    (h : ConcaveOn ℝ (Icc a b) f) (al : 0≤f a) (bl : 0≤f b)
    (l : a≤x) (r : x≤b) : 0≤f x := by
  rcases (l.trans r).eq_or_lt with e|p
  · rwa [show x=a by linarith]
  let t := (x-a)/(b-a)
  have u : 0<b-a := by linarith
  have tn : 0≤t := div_nonneg (sub_nonneg.mpr l) u.le
  have tb : 0≤1-t := sub_nonneg.mpr ((div_le_one u).mpr (by linarith))
  have d : t*(b-a)=x-a := div_mul_cancel₀ _ u.ne'
  have w := h.2 (show a∈Icc a b from ⟨le_rfl,p.le⟩)
    (show b∈Icc a b from ⟨p.le,le_rfl⟩) tb tn (by ring)
  simp only [smul_eq_mul] at w
  rw [show (1-t)*a+t*b=x by linarith] at w
  exact (add_nonneg (mul_nonneg tb al) (mul_nonneg tn bl)).trans w

theorem late_turn {A p : ℝ} (pl : 0<p) (pr : p<1)
    (peak : 1<A*p*(1-p)) :
    ∃ l : ℝ, 0<l ∧ l<p ∧ p<1-l ∧ A*l*(1-l)=1 := by
  let m := min p (1-p)
  have t : 0<m := lt_min pl (by linarith)
  have u : 1<A*m*(1-m) := by
    unfold m
    rcases le_total p (1-p) with h|h
    · rwa [min_eq_left h]
    rw [min_eq_right h]
    linarith
  obtain ⟨l,hl,he⟩ := intermediate_value_Icc t.le
    (show ContinuousOn (fun x : ℝ => A*x*(1-x)) (Icc 0 m) by fun_prop)
    (show (1:ℝ)∈Icc (A*0*(1-0)) (A*m*(1-m)) from ⟨by norm_num,u.le⟩)
  change A*l*(1-l)=1 at he
  have sm : l<m := hl.2.lt_of_ne (by intro q;rw [q] at he;linarith)
  have q := lt_min_iff.mp sm
  exact ⟨l,hl.1.lt_of_ne (by intro e;rw [←e] at he;norm_num at he),q.1,by linarith,he⟩

set_option maxHeartbeats 800000 in
theorem late_tangent {u v k g p : ℝ} (up : 0<u) (vp : 0<v) (gp : 0<g)
    (pl : 0<p) (pr : p<1) (peak : 1<2*g*(u+v)^2*p*(1-p))
    (touch : billGap u v k g p=0) (flat : billGrad u v k g p=0)
    (x : ℝ) (xl : 0≤x) (xr : x≤1) :
    g*delayTest u v k x (1-x) ≤ binEntropy x := by
  let A := 2*g*(u+v)^2
  let f := billGap u v k g
  have ap : 0<A := by unfold A;positivity
  obtain ⟨l,lp,lr,rl,e⟩ := late_turn pl pr peak
  have cont : Continuous f := by unfold f billGap delayTest;fun_prop
  have first (S : Set ℝ) (sub : S⊆Ioo 0 1) : DifferentiableOn ℝ f S :=
    fun y hy => (gap_grad u v k g (sub hy).1 (sub hy).2).differentiableAt.differentiableWithinAt
  have second (S : Set ℝ) (sub : S⊆Ioo 0 1) : DifferentiableOn ℝ (deriv f) S :=
    fun y hy => (gap_hess u v k g (sub hy).1 (sub hy).2).differentiableAt.differentiableWithinAt
  have calc2 (y : ℝ) (h : y∈Ioo (0:ℝ) 1) :
      deriv^[2] f y=A-1/(y*(1-y)) :=
    (gap_hess u v k g h.1 h.2).deriv
  have sub : interior (Icc l (1-l)) ⊆ Ioo (0:ℝ) 1 := by
    rw [interior_Icc];exact Ioo_subset_Ioo lp.le (by linarith)
  have cv : ConvexOn ℝ (Icc l (1-l)) f := by
    apply convexOn_of_deriv2_nonneg (convex_Icc _ _) cont.continuousOn (first _ sub) (second _ sub)
    intro y hy
    have q := sub hy
    rw [calc2 y q]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (mul_pos q.1 (sub_pos.mpr q.2))).mpr
    rw [interior_Icc] at hy
    linarith [mul_nonneg ap.le (mul_nonneg (sub_nonneg.mpr hy.1.le)
      (sub_nonneg.mpr hy.2.le))]
  have rder : derivWithin f (Ioi p) p=0 :=
    ((gap_grad u v k g pl pr).hasDerivWithinAt.derivWithin
      (uniqueDiffWithinAt_Ioi p)).trans flat
  have mid (y : ℝ) (h : y∈Icc l (1-l)) : 0≤f y := by
    have r : p ∈ interior (Icc l (1-l)) := by rw [interior_Icc];exact ⟨lr,rl⟩
    have w : f p≤f y := cv.isMinOn_of_rightDeriv_eq_zero r rder h
    rwa [show f p=0 from touch] at w
  have wing (a b : ℝ) (z : 0≤a) (o : b≤1) (outside : b≤l ∨ 1-l≤a) :
      ConcaveOn ℝ (Icc a b) f := by
    have w : interior (Icc a b) ⊆ Ioo (0:ℝ) 1 := by
      rw [interior_Icc];exact Ioo_subset_Ioo z o
    apply concaveOn_of_deriv2_nonpos (convex_Icc _ _) cont.continuousOn (first _ w) (second _ w)
    intro y hy
    have q := w hy
    rw [calc2 y q]
    apply sub_nonpos.mpr
    apply (le_div_iff₀ (mul_pos q.1 (sub_pos.mpr q.2))).mpr
    rw [interior_Icc] at hy
    have h1 := hy.1
    have h2 := hy.2
    rcases outside with h | h
    · linarith [mul_nonneg ap.le (mul_nonneg (show 0≤l-y by linarith)
        (show 0≤1-l-y by linarith))]
    linarith [mul_nonneg ap.le (mul_nonneg (show 0≤y-l by linarith)
      (show 0≤y-(1-l) by linarith))]
  have L : 0≤f 0 := by
    unfold f billGap
    rw [show delayTest u v k 0 (1-0)= -(v-k)^2 by unfold delayTest;ring]
    simp only [binEntropy_zero]
    linarith [mul_nonneg gp.le (sq_nonneg (v-k))]
  have U : 0≤f 1 := by
    unfold f billGap
    rw [show delayTest u v k 1 (1-1)= -(u-k)^2 by unfold delayTest;ring]
    simp only [binEntropy_one]
    linarith [mul_nonneg gp.le (sq_nonneg (u-k))]
  apply sub_nonneg.mp
  change 0≤f x
  rcases le_total x l with h|h
  · exact chord_nonneg (wing 0 l le_rfl (by linarith) (Or.inl le_rfl))
      L (mid l ⟨le_rfl,by linarith⟩) xl h
  rcases le_total x (1-l) with j|j
  · exact mid x ⟨h,j⟩
  exact chord_nonneg (wing (1-l) 1 (by linarith) le_rfl (Or.inr le_rfl))
    (mid (1-l) ⟨by linarith,le_rfl⟩) U j xr

/-- With the moment inequality, a single interior contact is enough
for a lower bound uniform over all finite tag alphabets. Equality of
the three exhibited cells and the PSD upper witness are analytic. -/
theorem three_cell_lower {Y : Type} [Fintype Y] (w d c h : Y → ℝ) {u v k g M p : ℝ}
    (up : 0<u) (vp : 0<v) (gp : 0<g)
    (pl : 0<p) (pr : p<1) (peak : 1<2*g*(u+v)^2*p*(1-p))
    (touch : billGap u v k g p=0) (flat : billGrad u v k g p=0)
    (wn : ∀ y, 0≤w y) (norm : ∑ y,w y=1)
    (dn : ∀ y,0≤d y) (cn : ∀ y,0≤c y) (dc : ∀ y,d y+c y≤1)
    (massD : ∑ y,w y*d y=1/4) (massN : ∑ y,w y*c y=1/2)
    (cap : (∑ y,w y*(u*d y-v*c y)^2)≤M)
    (bill : ∀ y,branchBill (d y) (c y) ≤ h y) :
    g*(2*k*(u/4+v/2)-k^2-M) ≤ ∑ y,w y*h y :=
  delayed_price w d c h up vp gp.le (late_tangent up vp gp pl pr peak touch flat)
    wn norm dn cn dc massD massN cap bill

end
end Suspension
