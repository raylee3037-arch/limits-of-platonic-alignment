import Escape

/-! The concrete positive-pair law, including the network on both arguments. -/
namespace Stable
noncomputable section

def popLoss (f₁ f₂ f₃ f₄ x y u v : ℝ) :=
  (5*(f₁-x/4)^2 + 5*(f₂-x/4)^2 + 5*(f₃-x/4)^2 +   (f₄-x/4)^2
  +5*(f₁-y/4)^2 + 5*(f₂-y/4)^2 +   (f₃-y/4)^2 + 5*(f₄-y/4)^2
  +3*(f₁-u/4)^2 + 3*(f₂-u/4)^2 + 5*(f₃-u/4)^2 + 5*(f₄-u/4)^2
  +3*(f₁-v/4)^2 + 3*(f₂-v/4)^2 + 5*(f₃-v/4)^2 + 5*(f₄-v/4)^2)/64

set_option maxHeartbeats 600000 in
theorem law_id {a b c t : ℝ} (f : frame a b c) (ht : t^2 = 2) (x y u v : ℝ) :
    16*popLoss (a+t*c) (a-t*c) (-a+t*b) (-a-t*b) x y u v - 15 =
      excess4 a b c t x y u v := by
  unfold frame at f
  unfold popLoss excess4
  linear_combination (15*b^2/2+8*c^2)*ht+15*f

theorem law_floor {a b c t : ℝ} (f : frame a b c) (ht : t^2 = 2) (x y u v : ℝ) :
    15/16 ≤ popLoss (a+t*c) (a-t*c) (-a+t*b) (-a-t*b) x y u v := by
  have e := law_id f ht x y u v
  linarith only [e,contrast_floor ht a b c x y u v,sq_nonneg c,
    sq_nonneg (contrast t x y-b)]

theorem sign_formula {a b c t : ℝ} (f : frame a b c) (ht : t^2 = 2) (r : ℝ)
    (hr : r^2 = 1) :
    ((a+t*c-r)^2+(a-t*c-r)^2+(-a+t*b+r)^2+(-a-t*b+r)^2)/4 = 2-2*a*r := by
  unfold frame at f
  linear_combination (b^2+c^2)/2*ht+f+hr

theorem best_sign (a : ℝ) : min (2-2*a*1) (2-2*a*(-1)) = D a := by
  unfold D
  rcases le_total a 0 with p|p
  · rw [abs_of_nonpos p,min_eq_right (by linarith)]; ring
  rw [abs_of_nonneg p,min_eq_left (by linarith)]; ring

@[ext] structure Position where
  a : ℝ
  c : ℝ
  q : ℝ
  l : ℝ

def rad (p : Position) := Real.sqrt (1-p.a^2-p.c^2)

def task (t : ℝ) (p : Position) :=
  let z₁ := p.a+t*p.c
  let z₂ := p.a-t*p.c
  let z₃ := -p.a+t*rad p
  let z₄ := -p.a-t*rad p
  let g := twoHead p.q p.l
  popLoss z₁ z₂ z₃ z₄ (g z₁) (g z₂) (g z₃) (g z₄)

def objective (t : ℝ) (p : Position) := 16*task t p - 15

theorem task_eq {p : Position} {t : ℝ} (h : 0 ≤ 1-p.a^2-p.c^2) (ht : t^2 = 2) :
    objective t p = network4 p.a (rad p) p.c t p.q p.l := by
  have f : frame p.a (rad p) p.c := by
    unfold frame rad
    rw [Real.sq_sqrt h]
    ring
  exact law_id f ht _ _ _ _

theorem task_min {t : ℝ} (ht : t^2 = 2) :
    objective t ⟨1,0,0,1⟩ = 0 ∧
    ∀ p : Position, 0 ≤ 1-p.a^2-p.c^2 → 0 ≤ objective t p ∧
      (objective t p = 0 → D p.a = 0) := by
  constructor
  · rw [task_eq (by norm_num) ht]
    simpa [rad] using exact_zero t
  intro p s
  rw [task_eq s ht]
  have f : frame p.a (rad p) p.c := by
    unfold frame rad
    rw [Real.sq_sqrt s]
    ring
  refine ⟨?_,exact_head ht f⟩
  unfold network4 excess4
  positivity

def zone (t : ℝ) (p : Position) : Prop :=
  0 < 1-p.a^2-p.c^2 ∧ |p.a+t*p.c| < 1/2 ∧ |p.a-t*p.c| < 1/2 ∧
  19/20 < -p.a+t*rad p ∧ -p.a-t*rad p < -(19/20)

theorem task_zone {t : ℝ} {p : Position} (ht : t^2 = 2) (z : zone t p) :
    objective t p = chart p.a (rad p) p.c p.q p.l := by
  obtain ⟨d,a,b,c,e⟩ := z
  rw [task_eq d.le ht,chart_formula _ _ ht a.le b.le c.le e.le]

end
end Stable
