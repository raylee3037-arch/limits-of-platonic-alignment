import Law
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Partial derivatives of the sixteen-outcome training loss. -/
namespace Stable
noncomputable section
open Filter Topology

def along (p v : Position) (r : ℝ) : Position :=
  ⟨p.a+r*v.a,p.c+r*v.c,p.q+r*v.q,p.l+r*v.l⟩

theorem along_zero (p v : Position) : along p v 0 = p := by simp [along]

theorem line_deriv (a b : ℝ) : HasDerivAt (fun r : ℝ => a + r*b) b 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a)

theorem zone_along {p : Position} {t : ℝ} (z : zone t p) (v : Position) :
    ∀ᶠ r : ℝ in 𝓝 0, zone t (along p v r) := by
  have a : ContinuousAt (fun r => (along p v r).a) 0 := (line_deriv p.a v.a).continuousAt
  have c : ContinuousAt (fun r => (along p v r).c) 0 := (line_deriv p.c v.c).continuousAt
  have d : ContinuousAt (fun r => 1-(along p v r).a^2-(along p v r).c^2) 0 :=
    (continuousAt_const.sub (a.pow 2)).sub (c.pow 2)
  have b : ContinuousAt (fun r => rad (along p v r)) 0 := d.sqrt
  have u : ContinuousAt (fun _ : ℝ => t) 0 := continuousAt_const
  obtain ⟨k,w,y,m,n⟩ := z
  have p₀ := continuousAt_const.eventually_lt d
    (show 0 < 1-(along p v 0).a^2-(along p v 0).c^2 by rwa [along_zero])
  have p₁ := (a.add (u.mul c)).abs.eventually_lt continuousAt_const
    (show |(along p v 0).a+t*(along p v 0).c| < 1/2 by rwa [along_zero])
  have p₂ := (a.sub (u.mul c)).abs.eventually_lt continuousAt_const
    (show |(along p v 0).a-t*(along p v 0).c| < 1/2 by rwa [along_zero])
  have p₃ := continuousAt_const.eventually_lt (a.neg.add (u.mul b))
    (show 19/20 < -(along p v 0).a+t*rad (along p v 0) by rwa [along_zero])
  have p₄ := (a.neg.sub (u.mul b)).eventually_lt continuousAt_const
    (show -(along p v 0).a-t*rad (along p v 0) < -(19/20) by rwa [along_zero])
  exact p₀.and (p₁.and (p₂.and (p₃.and p₄)))

def formula (p : Position) : Position :=
  let b := rad p
  let e := p.q*p.c-b
  ⟨p.a*((p.q-1)^2+1+2*e/b),2*p.c+2*e*(p.q+p.c/b),
   2*p.c*e+(p.q-1)*p.a^2,p.l⟩

def inner4 (x y : Position) := x.a*y.a + x.c*y.c + x.q*y.q + x.l*y.l

set_option maxHeartbeats 800000 in
theorem directional {p : Position} {t : ℝ} (ht : t^2 = 2) (z : zone t p) (v : Position) :
    HasDerivAt (fun r => objective t (along p v r)) (inner4 (formula p) v) 0 := by
  have da : HasDerivAt (fun r => (along p v r).a) v.a 0 := line_deriv _ _
  have dc : HasDerivAt (fun r => (along p v r).c) v.c 0 := line_deriv _ _
  have dq : HasDerivAt (fun r => (along p v r).q) v.q 0 := line_deriv _ _
  have dl : HasDerivAt (fun r => (along p v r).l) v.l 0 := line_deriv _ _
  have d0 := ((da.fun_pow 2).const_sub 1).sub (dc.fun_pow 2)
  have db := d0.sqrt (by simpa only [Pi.sub_apply,along_zero] using z.1.ne')
  have de := (dq.mul dc).sub db
  have dA := (((dq.sub_const 1).fun_pow 2).add_const 1)
  have dh := (((dc.fun_pow 2).add (de.fun_pow 2)).add
    ((dA.mul (da.fun_pow 2)).div_const 2)).add ((dl.fun_pow 2).div_const 2)
  refine HasDerivAt.congr_of_eventuallyEq (dh.congr_deriv ?_) ?_
  · have rb : 0 < Real.sqrt (1-p.a^2-p.c^2) := Real.sqrt_pos.mpr z.1
    norm_num [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,along_zero,inner4,formula,rad]
    field_simp
    ring
  exact (zone_along z v).mono fun _ hr => task_zone ht hr

def partialD (t : ℝ) (p v : Position) := deriv (fun r => objective t (along p v r)) 0
def gradient (t : ℝ) (p : Position) : Position :=
  ⟨partialD t p ⟨1,0,0,0⟩,partialD t p ⟨0,1,0,0⟩,
    partialD t p ⟨0,0,1,0⟩,partialD t p ⟨0,0,0,1⟩⟩

theorem gradient_eq {p : Position} {t : ℝ} (ht : t^2 = 2) (z : zone t p) :
    gradient t p = formula p := by
  have d : ∀ v, partialD t p v = inner4 (formula p) v := fun v => (directional ht z v).deriv
  ext <;> simp [gradient,d,inner4]

def descent (t : ℝ) (p : Position) : Position :=
  let g := gradient t p
  let α := 1/(100*(1+p.q^2))
  ⟨p.a-α*g.a,p.c-α*g.c,p.q-α*g.q,p.l-α*g.l⟩

def train (t : ℝ) (p : Position) : ℕ → Position
  | 0 => p
  | n+1 => descent t (train t p n)

end
end Stable
