import TimePrice
/-! Three white columns in the four-state R experiment. All quantities
below use the three complete cue and future basis vectors. -/
namespace Recall
noncomputable section
open Real

/-- Projection leverage of the future and cue rank-one test. -/
theorem critical_leverage {a b c u v w : ℝ} (hv : a^2+b^2+c^2=1)
    (hw : u^2+v^2+w^2=1) :
    u^2*(1-b^2)+(a*v+b*w)^2/2 ≤
      (1+u^2)/2-b^2*u^2-c^2*(1-u^2)/2 := by
  have e : (a*v+b*w)^2+(a*w-b*v)^2=(a^2+b^2)*(v^2+w^2) := by ring
  rw [show a^2+b^2=1-c^2 by linarith,show v^2+w^2=1-u^2 by linarith] at e
  nlinarith only [e,sq_nonneg (a*w-b*v)]

/-- The row cost is twice the first coordinate square plus the other two.
No restriction on past conditioning or on the scale of the measured gain. -/
theorem critical_row {f j k a b c u v w : ℝ} (hv : a^2+b^2+c^2=1)
    (hw : u^2+v^2+w^2=1)
    (cal : f*(a*v+b*w)+j*a*u+k*c*u=1) (p : ℝ) :
    2*p-p^2*((1+u^2)/2-b^2*u^2-c^2*(1-u^2)/2) ≤ 2*f^2+j^2+k^2 := by
  have e := mul_le_mul_of_nonneg_left (critical_leverage hv hw) (sq_nonneg p)
  have g := congrArg (fun r : ℝ => 2*p*r) cal
  have a0 := congrArg (fun r : ℝ => (p*u)^2*r) hv
  linarith only [e,g,a0,sq_nonneg (2*f-p*(a*v+b*w)),sq_nonneg (j-p*a*u),sq_nonneg (k-p*c*u)]

def upperLev (x z y : ℝ) := (1+y)/2-x*y-z*(1-y)/2

theorem min_weight {x y a A l : ℝ} (nx : 0 ≤ x) (na : 0 ≤ A)
    (nl : 0 ≤ l) (hy : l ≤ y) (ha : A ≤ a) : A*l*x ≤ a*x*y := by
  rw [mul_right_comm a]
  exact mul_le_mul_of_nonneg_right (mul_le_mul ha hy nl (na.trans ha)) nx

theorem critical_dual {x₁ x₂ x₃ z₁ z₂ z₃ y₁ y₂ y₃ A : ℝ}
    (x : x₁+x₂+x₃=1) (z : z₁+z₂+z₃=1) (y : y₁+y₂+y₃=1)
    (a : 1 ≤ A) (c : A ≤ 4)
    (x1 : 0 ≤ x₁) (x2 : 0 ≤ x₂) (x3 : 0 ≤ x₃)
    (z2 : 0 ≤ z₂) (z3 : 0 ≤ z₃)
    (h : y₂ ≤ y₁) (g : y₃ ≤ y₂) (n : 0 ≤ y₃) :
    A * upperLev x₁ z₁ y₁ + (2*A) * upperLev x₂ z₂ y₂ +
      4 * upperLev x₃ z₃ y₃ ≤ 2*A+2-(2*A-2)*y₃ := by
  have na : 0 ≤ A := by linarith
  have nl : 0 ≤ 1-y₁ := by linarith
  have m : A ≤ 2*A := by linarith
  have X := congrArg (fun r : ℝ => A*y₃*r) x
  have Z := congrArg (fun r : ℝ => A*(1-y₁)*r) z
  have Y := congrArg (fun r : ℝ => A*r) y
  unfold upperLev
  linarith only [X,Z,Y,min_weight x1 na n (g.trans h) le_rfl,min_weight x2 na n g m,
    min_weight x3 na n le_rfl c,
    min_weight z2 na nl (show 1-y₁ ≤ 1-y₂ by linarith) m,
    min_weight z3 na nl (show 1-y₁ ≤ 1-y₃ by linarith) c]

theorem critical_floor {s₁ s₂ s₃ a b c ε : ℝ}
    (dual : ((1+√2)/2)^2*s₁ + 2*((1+√2)/2)^2*s₂ + 4*s₃ ≤ 2*((1+√2)/2)^2+2)
    (one : 2*((1+√2)/2)-((1+√2)/2)^2*s₁ ≤ a)
    (two : 2*((2+√2)/2)-((2+√2)/2)^2*s₂ ≤ b)
    (three : 2*2-(2:ℝ)^2*s₃ ≤ c)
    (risk : a+b+c ≤ 3*(1+ε^2)) :
    (1/2+√2)/3 ≤ ε^2 := by
  have d : ((2+√2)/2)^2=2*((1+√2)/2)^2 := by
    nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [d] at two
  linarith only [dual,one,two,three,risk,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

def criticalPrice (g : ℝ) := g^2*(1+(1+√2)/(4-2*g^2))

theorem critical_minor {z g : ℝ} (unit : g^2 ≤ 1) :
    (z-g^2*(1+(1+√2)/4))*(1-g^2/2) ≥ g^4*((1+√2)/4)/2 ↔ criticalPrice g ≤ z := by
  have pos : 0 < 4-2*g^2 := by linarith
  have e : criticalPrice g = g^2 + g^2*(1+√2)/(4-2*g^2) := by
    unfold criticalPrice
    rw [mul_add,mul_one,← mul_div_assoc]
  rw [e,← le_sub_iff_add_le',div_le_iff₀ pos]
  constructor <;> intro ht <;> linarith only [ht]

structure NormalizedRow where
  f : ℝ
  j : ℝ
  k : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  cue : a^2+b^2+c^2=1
  output : u^2+v^2+w^2=1
  diagonal : f*(a*v+b*w)+j*a*u+k*c*u=1

def rowCost (m : NormalizedRow) := 2*m.f^2+m.j^2+m.k^2

/-- Rows are numbered in decreasing squared zero-coordinate of the future.
The three sum conditions follow from full orthonormal cue and future frames. -/
theorem four_state_crosstalk (m n l : NormalizedRow) {ε : ℝ}
    (x : m.b^2+n.b^2+l.b^2=1) (z : m.c^2+n.c^2+l.c^2=1)
    (y : m.u^2+n.u^2+l.u^2=1) (h : n.u^2 ≤ m.u^2) (g : l.u^2 ≤ n.u^2)
    (risk : rowCost m + rowCost n + rowCost l ≤ 3*(1+ε^2)) :
    (1/2+√2)/3 ≤ ε^2 := by
  have s := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have a : 1 ≤ ((1+√2)/2)^2 := by
    have sl : 1 ≤ √2 := by nlinarith [sqrt_nonneg (2:ℝ)]
    nlinarith
  have c : ((1+√2)/2)^2 ≤ 4 := by nlinarith [sqrt_nonneg (2:ℝ)]
  have e := critical_dual x z y a c (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    (sq_nonneg _) (sq_nonneg _) h g (sq_nonneg _)
  have d := e.trans (sub_le_self _ (mul_nonneg (by linarith) (sq_nonneg _)))
  exact critical_floor d (critical_row m.cue m.output m.diagonal _)
    (critical_row n.cue n.output n.diagonal _) (critical_row l.cue l.output l.diagonal _) risk

end
end Recall
