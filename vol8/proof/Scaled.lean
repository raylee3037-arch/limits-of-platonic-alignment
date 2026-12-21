import SignalAxes

/-! The two homogeneous inequalities and the remaining determinant test.
Only the left residual is assumed nonzero. -/
namespace Relations
noncomputable section

theorem exterior_scale {u v i j r a b H X Y c w : ℝ}
    (hu : u ≠ 0) (hi : j*u=i*v)
    (hc : c*u=a)
    (h : w*u*v ≤ r*H*(b*a-X*u+Y*v)^2) :
    w*i*j ≤ r*H*((b*c-X)*i+Y*j)^2 := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hu)
  calc
    w*i*j*u^2 = (w*u*v)*i^2 := by linear_combination w*i*u*hi
    _ ≤ r*H*(b*a-X*u+Y*v)^2*i^2 := mul_le_mul_of_nonneg_right h (sq_nonneg i)
    _ = r*H*((b*c-X)*i+Y*j)^2*u^2 := by
      have e : (b*a-X*u+Y*v)*i = ((b*c-X)*i+Y*j)*u := by
        linear_combination -b*i*hc-Y*hi
      rw [mul_assoc (r*H) _ (i^2),mul_assoc (r*H) _ (u^2),← mul_pow,← mul_pow,e]

theorem residual_lines {x y u v r a b d e z : ℝ}
    (hu : u ≠ 0) (hz : z*u=e)
    (h : a*u+d*v=r^2*e*x) (g : d*u+b*v= -r^2*e*y) :
    (-a+r^2*z*x)*u=d*v ∧ (-d-r^2*z*y)*u=b*v ∧
    a*b-d^2=r^2*z*(b*x+d*y) := by
  constructor
  · linear_combination r^2*x*hz-h
  constructor
  · linear_combination -r^2*y*hz-g
  · apply mul_right_cancel₀ hu
    linear_combination b*h-d*g-r^2*(b*x+d*y)*hz

variable {s : SignalPair}

def lineTest (s : SignalPair) (a : Axes s) (z i j : ℝ) : Prop :=
    16*((s.A+s.C)*(s.B+s.E)*a.V*a.W)*i*j ≤
    s.r*c00 s*(((s.m+s.r*(s.A+s.B))*z-s.X)*i+s.Y*j)^2

theorem homogeneous_exterior (b : BalancedPair s) (a : Axes s)
    {z : ℝ} (hu : s.n-s.r*s.X ≠ 0) (hz : z*(s.n-s.r*s.X)=s.A-s.B) :
    let l := s.m+s.r*(s.B+s.C)
    let k := s.m+s.r*(s.A+s.E)
    l*k-s.d^2=s.r^2*z*(k*s.X+s.d*s.Y) ∧
    lineTest s a z s.d (-l+s.r^2*z*s.X) ∧
    lineTest s a z k (-s.d-s.r^2*z*s.Y) := by
  obtain ⟨w,t⟩ := stationary_pair b
  obtain ⟨f,g,h⟩ := residual_lines hu hz w t
  have j := (oriented_exterior a b).2
  unfold coreGap at j
  exact ⟨h,exterior_scale hu f hz j,exterior_scale hu g hz j⟩

end
end Relations
