import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Separate algebraic certificate for the four-state appendix.
The three coordinates are coefficients of Z, ZA and A in the uniform law.
The constant direction is treated separately in the paper. -/
namespace Platonic
noncomputable section

structure Walsh where
  x : ℝ
  y : ℝ
  z : ℝ

def inner3 (u v : Walsh) : ℝ := u.x*v.x+u.y*v.y+u.z*v.z
def add3 (u v : Walsh) : Walsh := ⟨u.x+v.x,u.y+v.y,u.z+v.z⟩
def scale3 (a : ℝ) (v : Walsh) : Walsh := ⟨a*v.x,a*v.y,a*v.z⟩
def minus3 (u v : Walsh) : Walsh := ⟨u.x-v.x,u.y-v.y,u.z-v.z⟩
def axis : Walsh := ⟨1,0,0⟩
def normal3 (t s : ℝ) : Walsh := ⟨t,s,1-t⟩
def mirror (n v : Walsh) := minus3 v (scale3 (inner3 n v) n)
def core3 (v : Walsh) : Walsh := ⟨v.x,0,-v.z⟩
def turned (n v : Walsh) := mirror n (core3 (mirror n v))
def other (n : Walsh) := minus3 (scale3 2 (core3 n)) (scale3 (inner3 n (core3 n)) n)
def diff3 (n v : Walsh) := minus3 (core3 v) (turned n v)

theorem walsh_ext {u v : Walsh} (a : u.x = v.x) (b : u.y = v.y) (c : u.z = v.z) :
    u = v := by
  cases u; cases v; simp_all

theorem inner3_swap (u v : Walsh) : inner3 u v = inner3 v u := by
  unfold inner3
  ring

theorem normal_square {s t : ℝ} (h : s^2=1+2*t*(1-t)) :
    inner3 (normal3 t s) (normal3 t s)=2 := by
  unfold inner3 normal3
  dsimp
  linear_combination h

theorem mirror_inner (n : Walsh) (h : inner3 n n = 2) (v w : Walsh) :
    inner3 (mirror n v) (mirror n w) = inner3 v w := by
  have aux : inner3 (mirror n v) (mirror n w) =
      inner3 v w + (inner3 n n-2)*inner3 n v*inner3 n w := by
    simp only [mirror,minus3,scale3,inner3]
    ring
  rw [aux,h]
  ring

theorem mirror_twice (n : Walsh) (h : inner3 n n = 2) (v : Walsh) :
    mirror n (mirror n v) = v := by
  have r : inner3 n (mirror n v) = -inner3 n v := by
    calc
      _ = (1-inner3 n n)*inner3 n v := by
        simp only [inner3,mirror,minus3,scale3]
        ring
      _ = _ := by rw [h];ring
  unfold mirror at *
  rw [r]
  apply walsh_ext <;> simp only [minus3,scale3] <;> ring

theorem mirror_scale (n v : Walsh) (k : ℝ) :
    mirror n (scale3 k v) = scale3 k (mirror n v) := by
  apply walsh_ext <;> simp only [mirror,minus3,scale3,inner3] <;> ring

theorem turned_eigen {n v : Walsh} {k : ℝ} (h : inner3 n n = 2)
    (e : core3 v = scale3 k v) :
    turned n (mirror n v) = scale3 k (mirror n v) := by
  unfold turned
  rw [mirror_twice n h,e,mirror_scale]

theorem other_orth (n : Walsh) (h : inner3 n n = 2) : inner3 n (other n) = 0 := by
  calc
    _ = (2-inner3 n n)*inner3 n (core3 n) := by
      simp only [other,minus3,scale3,inner3]
      ring
    _ = 0 := by rw [h];ring

theorem other_square (n : Walsh) (h : inner3 n n = 2) :
    inner3 (other n) (other n) =
    4*inner3 (core3 n) (core3 n) - 2*(inner3 n (core3 n))^2 := by
  have r : inner3 (other n) (other n) =
      4*inner3 (core3 n) (core3 n) + (inner3 n n-4)*(inner3 n (core3 n))^2 := by
    simp only [other,minus3,scale3,inner3]
    ring
  rw [r,h];ring

theorem companion_square {s t : ℝ} (h : s^2=1+2*t*(1-t)) :
    inner3 (other (normal3 t s)) (other (normal3 t s)) = 2 := by
  rw [other_square _ (normal_square h)]
  simp only [inner3,normal3,core3]
  ring

/-- The difference is a symmetric exchange on two explicit directions. -/
theorem difference_formula (n v : Walsh) :
    diff3 n v = add3 (scale3 (inner3 n v / 2) (other n))
                       (scale3 (inner3 (other n) v / 2) n) := by
  apply walsh_ext <;>
    simp only [diff3,other,turned,mirror,core3,add3,minus3,scale3,inner3] <;> ring

theorem difference_exchange (n : Walsh) (h : inner3 n n = 2)
    (k : inner3 (other n) (other n) = 2) :
    diff3 n n = other n ∧ diff3 n (other n) = n := by
  have a := other_orth n h
  have b : inner3 (other n) n = 0 := (inner3_swap _ _).trans a
  rw [difference_formula, difference_formula n (other n),h,k,a,b]
  constructor <;> apply walsh_ext <;> simp only [add3,scale3] <;> ring

theorem difference_zero (n v : Walsh) (h : inner3 n v = 0)
    (k : inner3 (other n) v = 0) : diff3 n v = ⟨0,0,0⟩ := by
  rw [difference_formula,h,k]
  apply walsh_ext <;> simp only [add3,scale3] <;> ring

def signRisk (u v : Walsh) (k : ℝ) :=
  inner3 (minus3 u (scale3 k v)) (minus3 u (scale3 k v))

theorem sign_expansion (u v : Walsh) (k : ℝ) :
    signRisk u v k = inner3 u u+k^2*inner3 v v-2*k*inner3 u v := by
  simp only [signRisk,inner3,minus3,scale3]
  ring

theorem continuous_error {s t : ℝ} (h : s^2=1+2*t*(1-t)) (ht : t^2 ≤ 1) :
    min (signRisk axis (mirror (normal3 t s) axis) 1)
        (signRisk axis (mirror (normal3 t s) axis) (-1)) = 2*t^2 := by
  have a : inner3 axis axis = 1 := by simp [axis,inner3]
  have b : inner3 axis (mirror (normal3 t s) axis) = 1-t^2 := by
    simp only [axis,mirror,inner3,normal3,minus3,scale3]
    ring
  rw [sign_expansion,sign_expansion,mirror_inner _ (normal_square h),a,b]
  rw [min_eq_left (by linarith)]
  ring

theorem whole_interval {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 2) :
    ∃ t s : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ s^2 = 1+2*t*(1-t) ∧
      inner3 (normal3 t s) (normal3 t s) = 2 ∧
      inner3 (other (normal3 t s)) (other (normal3 t s)) = 2 ∧
      min (signRisk axis (mirror (normal3 t s) axis) 1)
          (signRisk axis (mirror (normal3 t s) axis) (-1)) = e := by
  let t := Real.sqrt (e/2)
  have a : 0 ≤ t := Real.sqrt_nonneg _
  have b : t^2=e/2 := Real.sq_sqrt (by linarith)
  have c : t ≤ 1 := by nlinarith
  have d : 0 ≤ 1+2*t*(1-t) := by nlinarith
  let s := Real.sqrt (1+2*t*(1-t))
  have r : s^2 = 1+2*t*(1-t) := Real.sq_sqrt d
  refine ⟨t,s,a,c,r,normal_square r,companion_square r,?_⟩
  rw [continuous_error r (by linarith)]
  linarith

/-- Walsh row vectors on the four equally likely events. -/
def a1 : Walsh := ⟨1,1,1⟩
def a2 : Walsh := ⟨1,-1,-1⟩
def a3 : Walsh := ⟨-1,-1,1⟩
def a4 : Walsh := ⟨-1,1,-1⟩

theorem walsh_norms :
    inner3 a1 a1 = 3 ∧ inner3 a2 a2 = 3 ∧
    inner3 a3 a3 = 3 ∧ inner3 a4 a4 = 3 := by
  norm_num [inner3,a1,a2,a3,a4]

theorem walsh_uniform (u v : Walsh) :
    (inner3 a1 u*inner3 a1 v+inner3 a2 u*inner3 a2 v+
    inner3 a3 u*inner3 a3 v+inner3 a4 u*inner3 a4 v)/4 = inner3 u v := by
  simp only [inner3,a1,a2,a3,a4]
  ring

theorem mirror_symmetric (n u v : Walsh) : inner3 u (mirror n v) = inner3 (mirror n u) v := by
  simp only [mirror,minus3,scale3,inner3]
  ring

theorem core_symmetric (u v : Walsh) : inner3 u (core3 v) = inner3 (core3 u) v := by
  simp only [inner3,core3]
  ring

theorem turned_symmetric (n u v : Walsh) : inner3 u (turned n v) = inner3 (turned n u) v := by
  unfold turned
  rw [mirror_symmetric, core_symmetric, ← mirror_symmetric]

def stepLaw (c : ℝ) (n u v : Walsh) :=
  (1+c*(inner3 u v+inner3 u (turned n v)))/4

theorem step_symmetric (c : ℝ) (n u v : Walsh) :
    stepLaw c n u v = stepLaw c n v u := by
  unfold stepLaw
  rw [inner3_swap u v,turned_symmetric n u v,inner3_swap (turned n u) v]

theorem step_total (c : ℝ) (n v : Walsh) :
    stepLaw c n a1 v + stepLaw c n a2 v + stepLaw c n a3 v + stepLaw c n a4 v = 1 := by
  simp only [stepLaw,inner3,a1,a2,a3,a4]
  ring

theorem step_action (c : ℝ) (n u v : Walsh) :
    stepLaw c n a1 v*inner3 a1 u + stepLaw c n a2 v*inner3 a2 u +
    stepLaw c n a3 v*inner3 a3 u + stepLaw c n a4 v*inner3 a4 u =
    c*(inner3 u v + inner3 (turned n u) v) := by
  rw [← turned_symmetric]
  simp only [stepLaw,inner3,a1,a2,a3,a4]
  ring

theorem norm_nonnegative (v : Walsh) : 0 ≤ inner3 v v := by
  unfold inner3
  nlinarith [sq_nonneg v.x,sq_nonneg v.y,sq_nonneg v.z]

theorem inner_lower {u v : Walsh} (a : inner3 u u ≤ 3) (b : inner3 v v ≤ 3) :
    -3 ≤ inner3 u v := by
  have h := norm_nonnegative (add3 u v)
  simp only [inner3,add3] at *
  linarith

theorem step_positive {n u v : Walsh} {c : ℝ} (lc : 0 < c) (hc : 6*c < 1)
    (h : inner3 n n = 2) (a : inner3 u u = 3) (b : inner3 v v = 3) :
    0 < stepLaw c n u v := by
  have k : inner3 (turned n v) (turned n v) ≤ 3 := by
    unfold turned
    rw [mirror_inner n h]
    have hv := (mirror_inner n h v v).trans b
    simp only [inner3,core3] at *
    nlinarith [sq_nonneg (mirror n v).y]
  have l := inner_lower a.le b.le
  have r := inner_lower a.le k
  have p := mul_le_mul_of_nonneg_left (add_le_add l r) lc.le
  unfold stepLaw
  linarith

/-- Centered dimension two. A fixed Frobenius difference and two fixed
simple spectra determine the square of the leading cosine. -/
def diff_two (a b c d q r : ℝ) :=
    (a-(d+(c-d)*q^2))^2+(b-(c-(c-d)*q^2))^2+2*((c-d)*q*r)^2

theorem two_plane_formula (a b c d q r : ℝ) (h : q^2+r^2=1) :
    diff_two a b c d q r = (a-c)^2+(b-d)^2+2*(a-b)*(c-d)*(1-q^2) := by
  unfold diff_two
  linear_combination 2*(c-d)^2*q^2*h

theorem three_states_rigid {a b c d q r u v : ℝ} (p : b < a) (w : d < c)
    (h : q^2+r^2=1) (k : u^2+v^2=1)
    (f : diff_two a b c d q r = diff_two a b c d u v) : q^2 = u^2 := by
  rw [two_plane_formula _ _ _ _ _ _ h,two_plane_formula _ _ _ _ _ _ k] at f
  have l : 0 < 2*(a-b)*(c-d) :=
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr p)) (sub_pos.mpr w)
  apply mul_left_cancel₀ l.ne'
  linarith

end
end Platonic
