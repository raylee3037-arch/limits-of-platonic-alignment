import Envelope
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
/-! The scalar and Hilbert steps for sharp partial disclosure.
The two branches may be used at different edges. The ball centre is
the same, so a single polar orientation works on the entire triangle. -/
namespace Suspension
noncomputable section
open Real
open scoped InnerProductSpace

def factor (A u : ℝ) := √(1-u)-A*√u
def dualSlope (A u d : ℝ) :=
  (factor A u / √(1-u)+factor A u*A / √u)/(2-2*d*u)

theorem budget_window {d x y u : ℝ} (hd : 0≤d) (hv : d≤3/4)
    (hx : 0≤x) (ax : x≤1) (hy : 0≤y) (ay : y≤1) (hu : u≤1/64)
    (budget : charge d x + charge d y ≤ 2*charge d u) : x≤1/16 := by
  unfold charge at budget
  have t (z : ℝ) (lo : 0≤z) (hi : z≤1) : d*z^2≤z := by
    nlinarith [mul_le_mul_of_nonneg_right hv (sq_nonneg z)]
  linarith [t x hx ax,t y hy ay,mul_nonneg hd (sq_nonneg u)]

theorem tilt_roots {x u : ℝ} (hx : 0≤x) (ax : x≤1/16) (hu : 0<u) (au : u≤1/64) :
    16*(√(1-x)-√(1-u))^2≤(√x-√u)^2 ∧ 4*(x-u)^2≤(√x-√u)^2 := by
  have a : 3/4≤√(1-x) := Real.le_sqrt_of_sq_le (by linarith)
  have b : 3/4≤√(1-u) := Real.le_sqrt_of_sq_le (by linarith)
  have c : √x≤1/4 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have d : √u≤1/8 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have e (p q : ℝ) : ((p-q)*(p+q))^2=(p-q)^2*(p+q)^2 := mul_pow _ _ _
  have s : (√(1-x)-√(1-u))^2*(√(1-x)+√(1-u))^2=(x-u)^2 := by
    rw [← e,mul_comm (_-_) (_+_),← sq_sub_sq,Real.sq_sqrt (by linarith),Real.sq_sqrt (by linarith)]
    ring
  have t : (√x-√u)^2*(√x+√u)^2=(x-u)^2 := by
    rw [← e,mul_comm (_-_) (_+_),← sq_sub_sq,Real.sq_sqrt hx,Real.sq_sqrt hu.le]
  have k := pow_le_pow_left₀ (show 0≤√x+√u by positivity)
    (show √x+√u≤3/8 by linarith) 2
  have l := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/2)
    (show 3/2≤√(1-x)+√(1-u) by linarith) 2
  have hi := mul_le_mul_of_nonneg_left k (sq_nonneg (√x-√u))
  have lo := mul_le_mul_of_nonneg_left l (sq_nonneg (√(1-x)-√(1-u)))
  constructor <;> linarith [sq_nonneg (√x-√u)]

theorem column_envelope {x u A d v : ℝ}
    (hx : 0≤x) (ax : x≤1/16) (hu : 0<u) (au : u≤1/64)
    (ha : 1/2≤A) (aa : A≤1) (hd : 0≤d) (ad : d≤3/4) (av : v≤√x) :
    0≤dualSlope A u d ∧
    (2*factor A u-√(1-x)+A*v)^2+(1+A^2)*(x-v^2) ≤
      (factor A u)^2+dualSlope A u d*(charge d x-charge d u) := by
  let B := √(1-u)
  let C := √u
  let g := factor A u
  let P := g/B
  let Q := g*A/C
  let w := dualSlope A u d
  have bl : 15/16≤B := Real.le_sqrt_of_sq_le (by linarith)
  have bp : 0<B := by linarith
  have cp : 0<C := Real.sqrt_pos.mpr hu
  have cm : C≤1/8 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have a : 0≤A := by linarith
  have e : g=B-A*C := rfl
  have gl : 4/5≤g := by nlinarith [mul_le_mul aa cm cp.le (by norm_num)]
  have gp : 0≤g := by linarith
  have p1 : P≤1 := (div_le_iff₀ bp).mpr (by nlinarith)
  have p0 : 0≤P := div_nonneg gp bp.le
  have q1 : 16/5≤Q := (le_div_iff₀ cp).mpr (by nlinarith)
  have dn : 0<2-2*d*u := by nlinarith
  have cost : w*d≤(2/5)*(1+Q) := by
    change (P+Q)/(2-2*d*u)*d ≤ _
    rw [div_mul_eq_mul_div,div_le_iff₀ dn]
    have hi : d≤2/5*(2-2*d*u) := by nlinarith
    have q0 : 0≤1+Q := by linarith
    have t := mul_le_mul (show P+Q≤1+Q by linarith) hi hd q0
    linarith
  refine ⟨div_nonneg (show 0≤P+Q by linarith) dn.le,?_⟩
  have yt : √(1-x)≤1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have r : √x≤1/4 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  refine (farthest_column ha gl yt r (Real.sq_sqrt hx).symm av).trans ?_
  let s := √(1-x)-B
  let t := √x-C
  have p : P*B=g := div_mul_cancel₀ _ bp.ne'
  have q : Q*C=g*A := div_mul_cancel₀ _ cp.ne'
  have b : x-u= -2*B*s-s^2 := by
    dsimp [s,B]
    nlinarith [Real.sq_sqrt (show 0≤1-u by linarith),Real.sq_sqrt (show 0≤1-x by linarith)]
  have c : x-u=2*C*t+t^2 := by
    dsimp [t,C]
    nlinarith [Real.sq_sqrt hx,Real.sq_sqrt hu.le]
  have pair := tilt_roots hx ax hu au
  have h := charge_line a aa p1 q1 e p q b c pair.1 pair.2
    (show w*(2-2*d*u)=P+Q from div_mul_cancel₀ _ dn.ne') cost
  simpa only [s,t,add_sub_cancel] using h

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem ball_overlap (X Y T : E) (left : ‖X-(T+T)‖^2≤‖T‖^2)
    (right : ‖Y-(T+T)‖^2≤‖T‖^2) : ‖T‖^2 ≤ ⟪X,Y⟫_ℝ := by
  have nonneg := sq_nonneg ‖(X+Y)-(T+T)‖
  simp only [norm_sub_sq_real,norm_add_sq_real,inner_add_left,inner_add_right,
    real_inner_self_eq_norm_sq] at left right nonneg
  linarith

theorem disclosure_inverse {a r x : ℝ} (e : r=(1-a^2)*x) (ax : 0≤x) (b : x≤1)
    (ha : 0≤a) :
    2-(factor a x)^2/2=3/2+r/2+√((x-r)*(1-x)) := by
  have h : (x-r)*(1-x)=(a*√x*√(1-x))^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt ax,Real.sq_sqrt (by linarith),e];ring
  rw [h,Real.sqrt_sq (by positivity)]
  unfold factor
  nlinarith [Real.sq_sqrt ax,Real.sq_sqrt (show 0≤1-x by linarith),
    congrArg (fun t => a^2*t) (Real.sq_sqrt ax)]

end
end Suspension
