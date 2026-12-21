import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Basic.Real.Basic

/-! Algebra of the optimality matrix in the two signal planes.
Use f1,f2,e1,e2 coordinates. No division by the cross determinant,
an eigenvalue gap or the cross score is needed for the exterior test. -/
namespace Relations
noncomputable section

theorem quadratic_slope {a b c : ℝ} (ha : 0 ≤ a)
    (h : ∀ z : ℝ, 0 ≤ a*z^2+2*b*z+c) : b^2 ≤ a*c := by
  rcases ha.eq_or_lt with h0|h0
  · subst a
    by_cases h1 : b=0
    · simp [h1]
    have e := h (-(c+1)/(2*b))
    have z : 2*b*(-(c+1)/(2*b)) = -(c+1) := by field_simp
    rw [z] at e
    linarith only [e]
  · have e := h (-b/a)
    field_simp at e
    linarith

def slackBlock (r H p q t j k z u v : ℝ) :=
    r*H*z^2+2*r*z*(p*u-q*v)+j*u^2+k*v^2-2*r*t*u*v

theorem cross_from_positive {r H p q t j k : ℝ}
    (hr : 0<r) (hh : 0≤H) (pos : ∀ z u v, 0≤slackBlock r H p q t j k z u v)
    (z u v : ℝ) :
    4*r*(p*q-H*t)*u*v ≤ H*slackBlock r H p q t j k z u v := by
  have a := quadratic_slope (b:=r*(p*u+q*v)) (c:=j*u^2+k*v^2+2*r*t*u*v)
    (mul_nonneg hr.le hh) (fun x => by
      have w := pos x u (-v)
      unfold slackBlock at w
      linarith only [w])
  have y := sq_nonneg (H*z+p*u-q*v)
  unfold slackBlock
  apply le_of_mul_le_mul_left _ hr
  linarith only [a,mul_nonneg (sq_nonneg r) y]

theorem exterior_budget {r H p q t j k z u v R L : ℝ}
    (hr : 0<r) (hh : 0≤H)
    (pos : ∀ x s w, 0≤slackBlock r H p q t j k x s w)
    (account : slackBlock r H p q t j k z u v = L*(r*R-L)) :
    0≤L*(r*R-L) ∧ 16*(p*q-H*t)*u*v ≤ r*H*R^2 := by
  have c := cross_from_positive hr hh pos z u v
  rw [account] at c
  refine ⟨account ▸ pos z u v, ?_⟩
  apply le_of_mul_le_mul_left _ hr
  linarith only [c,mul_nonneg hh (sq_nonneg (r*R-2*L))]

/-- A symmetric transition on two local planes, its sampling ratio
    and the dual diagonal shifts. -/
structure SignalPair where
  r : ℝ
  A : ℝ
  B : ℝ
  C : ℝ
  E : ℝ
  X : ℝ
  Y : ℝ
  m : ℝ
  b : ℝ
  n : ℝ
  d : ℝ
  l : ℝ
  k : ℝ

def zLeft (s : SignalPair) (x y u v : ℝ) :=
    s.r*s.A*x+s.m*y-s.r*s.X*u+s.b*v
def zRight (s : SignalPair) (x y u v : ℝ) :=
    s.m*x+s.r*s.B*y+s.n*u-s.r*s.Y*v
def wLeft (s : SignalPair) (x y u v : ℝ) :=
    -s.r*s.X*x+s.n*y+s.r*s.C*u+s.d*v
def wRight (s : SignalPair) (x y u v : ℝ) :=
    s.b*x-s.r*s.Y*y+s.d*u+s.r*s.E*v

def pairedQuadratic (s : SignalPair) (x y u v : ℝ) :=
  s.l*(x^2+u^2)+s.k*(y^2+v^2) -
    ((zLeft s x y u v)^2+(zRight s x y u v)^2+
     (wLeft s x y u v)^2+(wRight s x y u v)^2)

def c00 (s : SignalPair) := (s.A+s.B)*s.m-s.X*s.n-s.Y*s.b
def c10 (s : SignalPair) := (s.B+s.C)*s.n-s.X*s.m-s.Y*s.d
def c01 (s : SignalPair) := (s.A+s.E)*s.b-s.Y*s.m-s.X*s.d
def c11 (s : SignalPair) := (s.C+s.E)*s.d-s.X*s.b-s.Y*s.n
def freeLeft (s : SignalPair) := s.l-(s.n^2+s.d^2+s.r^2*(s.C^2+s.X^2))
def freeRight (s : SignalPair) := s.k-(s.b^2+s.d^2+s.r^2*(s.E^2+s.Y^2))

structure BalancedPair (s : SignalPair) : Prop where
  hr : 0<s.r
  cap : ∀ x y u v, 0≤pairedQuadratic s x y u v
  ea : zLeft s (s.r*s.A+s.m) (s.r*s.B+s.m) (s.n-s.r*s.X) (s.b-s.r*s.Y)=s.l
  eb : zRight s (s.r*s.A+s.m) (s.r*s.B+s.m) (s.n-s.r*s.X) (s.b-s.r*s.Y)=s.k
  ec : wLeft s (s.r*s.A+s.m) (s.r*s.B+s.m) (s.n-s.r*s.X) (s.b-s.r*s.Y)=0
  ed : wRight s (s.r*s.A+s.m) (s.r*s.B+s.m) (s.n-s.r*s.X) (s.b-s.r*s.Y)=0

variable {s : SignalPair}

set_option maxHeartbeats 3000000 in
theorem reduce_paired (b : BalancedPair s) (x y u v : ℝ) :
    pairedQuadratic s x y u v =
    slackBlock s.r (c00 s) (c10 s) (c01 s) (c11 s)
        (freeLeft s) (freeRight s) (x-y) u v := by
  obtain ⟨_,_,ea,eb,ec,ed⟩ := b
  unfold pairedQuadratic slackBlock c00 c10 c01 c11 freeLeft freeRight
  unfold zLeft zRight wLeft wRight at *
  linear_combination -x^2*ea - y^2*eb - 2*x*u*ec - 2*y*v*ed

def coreGap (s : SignalPair) :=
   (s.m+s.r*(s.A+s.B))*(s.A-s.B)-s.X*(s.n-s.r*s.X)+s.Y*(s.b-s.r*s.Y)

theorem split_dual (b : BalancedPair s) :
    s.l = (s.r*s.B+s.m)^2+(s.b-s.r*s.Y)^2+s.r*coreGap s ∧
    s.k = (s.r*s.A+s.m)^2+(s.n-s.r*s.X)^2-s.r*coreGap s := by
  have e := b.ea
  have f := b.eb
  unfold zLeft at e
  unfold zRight at f
  unfold coreGap
  constructor <;> linarith only [e,f]

theorem evaluate_dual (b : BalancedPair s) :
    pairedQuadratic s (s.r*s.A+s.m) (s.r*s.B+s.m)
      (s.n-s.r*s.X) (s.b-s.r*s.Y) =
    (s.l-s.k)*(s.r*coreGap s-(s.l-s.k)) := by
  obtain ⟨e,f⟩ := split_dual b
  unfold pairedQuadratic
  rw [b.ea,b.eb,b.ec,b.ed]
  linear_combination -s.k*e - s.l*f

theorem paired_exterior (b : BalancedPair s) :
    0 ≤ (s.l-s.k)*(s.r*coreGap s-(s.l-s.k)) ∧
    16*(c10 s*c01 s-c00 s*c11 s)*(s.n-s.r*s.X)*(s.b-s.r*s.Y) ≤
      s.r*c00 s*(coreGap s)^2 := by
  have cap : ∀ x u v, 0 ≤ slackBlock s.r (c00 s) (c10 s) (c01 s) (c11 s)
      (freeLeft s) (freeRight s) x u v := by
    intro x u v
    simpa only [reduce_paired b,sub_zero] using b.cap x 0 u v
  have hh : 0≤c00 s := by
    have l := cap 1 0 0
    unfold slackBlock at l
    exact nonneg_of_mul_nonneg_right (by linarith only [l]) b.hr
  have out := evaluate_dual b
  rw [reduce_paired b] at out
  exact exterior_budget b.hr hh cap out

theorem stationary_pair (b : BalancedPair s) :
    (s.m+s.r*(s.B+s.C))*(s.n-s.r*s.X)+s.d*(s.b-s.r*s.Y) =
       s.r^2*(s.A-s.B)*s.X ∧
    s.d*(s.n-s.r*s.X)+(s.m+s.r*(s.A+s.E))*(s.b-s.r*s.Y) =
       -s.r^2*(s.A-s.B)*s.Y := by
  have h := b.ec
  have g := b.ed
  unfold wLeft at h
  unfold wRight at g
  constructor <;> linarith only [h,g]

end
end Relations
