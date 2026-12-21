import Exterior
import Mathlib.Tactic.Ring

/-! Coordinate identities used by the unrestricted prediction certificate.
The columns at the two sites have local coordinates (a,0), (a d,k).
Both basis changes have the same orientation, even for the opposite sign. -/
namespace Relations
noncomputable section

theorem object_axes (a b e f k l c t x y o p : ℝ) :
    let U := a*b*(c+t*(e+f)-c*e*f)
    let V := a*(t-c*e)*l
    let W := b*(t-c*f)*k
    let L := c*k*l
    let j := a*o
    let i := b*p
    let z := j*e+o*x*k
    let w := o*k-j*e*x
    let q := i*f+p*y*l
    let u := p*l-i*f*y
    j*(c*i+t*q)+z*(t*i-c*q)=o*p*(U+V*y+W*x-L*x*y) ∧
    u*(t*j-c*z)-i*y*(c*j+t*z)=o*p*(V-L*x-y*(U+W*x)) ∧
    w*(t*i-c*q)-j*x*(c*i+t*q)=o*p*(W-L*y-x*(U+V*y)) ∧
    j*x*(c*i*y-t*u)-w*(t*i*y+c*u)=o*p*(U*x*y-V*x-W*y-L) := by
  dsimp
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

structure Axes (s : SignalPair) where
  x : ℝ
  y : ℝ
  z : ℝ
  U : ℝ
  V : ℝ
  W : ℝ
  L : ℝ
  q : ℝ
  orient : z=1 ∨ z= -1
  normal : q^2*(1+x^2)*(1+y^2)=1
  hC : s.C=s.A*x^2
  hE : s.E=s.B*y^2
  hX : s.X=z*s.A*x
  hY : s.Y=z*s.B*y
  hm : s.m=z*q*(U+V*y+W*x-L*x*y)
  hb : s.b=q*(V-L*x-y*(U+W*x))
  hn : s.n=q*(W-L*y-x*(U+V*y))
  hd : s.d=z*q*(U*x*y-V*x-W*y-L)

variable {s : SignalPair} (a : Axes s)

theorem sum_difference :
    s.m+s.d=a.z*a.q*((a.U-a.L)*(1+a.x*a.y)+(a.W-a.V)*(a.x-a.y)) ∧
    s.m-s.d=a.z*a.q*((a.U+a.L)*(1-a.x*a.y)+(a.W+a.V)*(a.x+a.y)) := by
  rw [a.hm,a.hd]
  constructor <;> ring

set_option maxHeartbeats 1800000 in
theorem cross_axes :
    let h := s.A+s.C
    let g := s.B+s.E
    c00 s=a.z*a.q*((h+g)*a.U+h*a.V*a.y+g*a.W*a.x) ∧
    c10 s=a.q*(g*a.W-a.x*((h+g)*a.U+h*a.V*a.y)) ∧
    c01 s=a.q*(h*a.V-a.y*((h+g)*a.U+g*a.W*a.x)) ∧
    c11 s=a.z*a.q*((h+g)*a.U*a.x*a.y-h*a.V*a.x-g*a.W*a.y) := by
  dsimp
  unfold c00 c10 c01 c11
  rw [a.hm,a.hb,a.hn,a.hd,a.hC,a.hE,a.hX,a.hY]
  rcases a.orient with sig|sig <;> rw [sig] <;> refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem det_axes_aux (x y u v w q : ℝ) (norm : q^2*(1+x^2)*(1+y^2)=1) :
    q*(w-x*(u+v*y))*(q*(v-y*(u+w*x)))-
    q*(u+v*y+w*x)*(q*(u*x*y-v*x-w*y))=v*w := by
  linear_combination v*w*norm

theorem det_axes :
    c10 s*c01 s-c00 s*c11 s=(s.A+s.C)*(s.B+s.E)*a.V*a.W := by
  obtain ⟨e,f,g,h⟩ := cross_axes a
  rw [e,f,g,h]
  have n := det_axes_aux a.x a.y ((s.A+s.C+(s.B+s.E))*a.U) ((s.A+s.C)*a.V)
    ((s.B+s.E)*a.W) a.q a.normal
  rcases a.orient with sig|sig <;> rw [sig] <;>
    simp only [one_mul,neg_mul,mul_neg,neg_neg] <;> rw [n] <;> ring

theorem dual_difference (s : SignalPair) (b : BalancedPair s) (a : Axes s) :
    s.l-s.k=s.r^2*((s.A+s.C)*s.A-(s.B+s.E)*s.B)+s.b^2-s.n^2 := by
  have e := b.ea
  have f := b.eb
  unfold zLeft at e
  unfold zRight at f
  rw [← e,← f,a.hC,a.hE,a.hX,a.hY]
  rcases a.orient with sig|sig <;> rw [sig] <;> ring

theorem oriented_exterior (b : BalancedPair s) :
    0 ≤ (s.l-s.k)*(s.r*coreGap s-(s.l-s.k)) ∧
    16*((s.A+s.C)*(s.B+s.E)*a.V*a.W)*(s.n-s.r*s.X)*(s.b-s.r*s.Y) ≤
      s.r*c00 s*(coreGap s)^2 := by
  rw [← det_axes a]
  exact paired_exterior b

end
end Relations
