import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Which two contrast strengths can a two-state early write realize?
a, e, h are the conditional laws of the public symbol on the three objects. -/
namespace Relations
noncomputable section
open Finset
variable {B : Type} [Fintype B] {a e h : B → ℝ} {x y : ℝ}

def bothMass (p q : ℝ) := p*q/(p+q)
def leftOpen (a h : B → ℝ) := 1 - 2 * ∑ j, bothMass (a j) (h j)
structure EarlyTwo (a e h : B → ℝ) : Prop where
  pos : ∀ j, 0 ≤ a j ∧ 0 ≤ e j ∧ 0 ≤ h j
  total : (∑ j, a j)=1 ∧ (∑ j, e j)=1 ∧ (∑ j, h j)=1
  sparse : ∀ j, a j=0 ∨ e j=0 ∨ h j=0

theorem mass_upper {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (w : ℝ) :
    (1+w)^2 * bothMass p q ≤ w^2*p + q := by
  by_cases s : p+q=0
  · have z : p=0 := by linarith
    simp [z,bothMass,hq]
  · rw [bothMass,← mul_div_assoc,div_le_iff₀ (lt_of_le_of_ne (add_nonneg hp hq) (Ne.symm s))]
    nlinarith only [sq_nonneg (w*p-q)]

theorem separate_mass {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (s : p=0 ∨ q=0 ∨ r=0) (u v : ℝ) :
    (1+u)^2 * bothMass p r+(1+v)^2 * bothMass q r ≤ u^2*p+v^2*q+r := by
  rcases s with p0|q0|r0
  · simpa [bothMass,p0] using mass_upper hq hr v
  · simpa [bothMass,q0] using mass_upper hp hr u
  · simp only [bothMass,r0,mul_zero,zero_div,add_zero]
    positivity

theorem allocation_bound (w : EarlyTwo a e h) (u v : ℝ) :
    (1+u)^2 * (1-leftOpen a h) / 2 + (1+v)^2 * (1-leftOpen e h) / 2 ≤
      u^2+v^2+1 := by
  have b := sum_le_sum (s:=univ) (fun j _ => separate_mass
    (w.pos j).1 (w.pos j).2.1 (w.pos j).2.2 (w.sparse j) u v)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib,
      ← mul_sum,← mul_sum,w.total.1,w.total.2.1,w.total.2.2] at b
  unfold leftOpen
  linarith only [b]

def shareR (x : ℝ) := (1-x)/(1+x)

theorem share_eq (hx : 0≤x) :
    (1+shareR x)^2*(1-x)/2-(shareR x)^2=shareR x := by
  unfold shareR
  field_simp
  ring

theorem share_region (hx : 0≤x) (hy : 0≤y) :
    shareR x + shareR y ≤ 1 ↔ 1 ≤ x+y+3*x*y := by
  unfold shareR
  have px : 0<1+x := by positivity
  have py : 0<1+y := by positivity
  rw [div_add_div _ _ px.ne' py.ne',div_le_iff₀ (mul_pos px py)]
  constructor <;> intro h₁ <;> linarith only [h₁]

theorem early_necessary (w : EarlyTwo a e h)
    (hx : 0≤leftOpen a h) (hy : 0≤leftOpen e h) :
    1 ≤ leftOpen a h + leftOpen e h + 3*leftOpen a h*leftOpen e h := by
  apply (share_region hx hy).mp
  linarith only [allocation_bound w (shareR (leftOpen a h)) (shareR (leftOpen e h)),
    share_eq hx,share_eq hy]

def writeA (i : Fin 3) : ℝ := if i=0 then 1 else 0
def writeE (i : Fin 3) : ℝ := if i=1 then 1 else 0
def writeR (x y : ℝ) (i : Fin 3) : ℝ :=
  if i=0 then shareR x else if i=1 then shareR y else 1-shareR x-shareR y

theorem hit_share (hx : 0≤x) (h1 : x≤1) : 1-2*bothMass 1 (shareR x)=x := by
  have p : 0<1+shareR x := by
    have q : 0≤shareR x := div_nonneg (sub_nonneg.mpr h1) (by positivity)
    linarith
  unfold bothMass
  have goal : 2*(1 * shareR x)=(1-x)*(1+ shareR x) := by
    unfold shareR
    field_simp
    ring
  rw [← mul_div_assoc,(div_eq_iff p.ne').mpr goal,sub_sub_cancel]

theorem early_realization (hx : 0≤x) (hy : 0≤y) (tx : x≤1) (ty : y≤1)
    (r : 1 ≤ x+y+3*x*y) : EarlyTwo writeA writeE (writeR x y) ∧
    leftOpen writeA (writeR x y)=x ∧ leftOpen writeE (writeR x y)=y := by
  have c := (share_region hx hy).mpr r
  have u : 0≤shareR x := div_nonneg (sub_nonneg.mpr tx) (by positivity)
  have v : 0≤shareR y := div_nonneg (sub_nonneg.mpr ty) (by positivity)
  have p : 0≤1-shareR x-shareR y := by linarith
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro i
    simp only [writeA,writeE,writeR]
    split_ifs <;> simp [u,v,p]
  · norm_num [writeA,writeE,writeR,Fin.sum_univ_succ]
  · intro i
    by_cases t : i=0
    · subst i;norm_num [writeE]
    · simp [writeA,t]
  · simpa [leftOpen,writeA,writeR,Fin.sum_univ_succ,bothMass] using hit_share hx tx
  · simpa [leftOpen,writeE,writeR,Fin.sum_univ_succ,bothMass] using hit_share hy ty


theorem left_range (ha : ∀ j, 0 ≤ a j) (hh : ∀ j, 0 ≤ h j)
    (ta : (∑ j, a j)=1) (th : (∑ j, h j)=1) :
    0 ≤ leftOpen a h ∧ leftOpen a h ≤ 1 := by
  have l := sum_le_sum (s:=univ) (fun j _ => mass_upper (ha j) (hh j) 1)
  rw [← mul_sum,sum_add_distrib,← mul_sum,ta,th] at l
  have v : 0 ≤ ∑ j, bothMass (a j) (h j) := sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg (ha j) (hh j)) (add_nonneg (ha j) (hh j))
  unfold leftOpen
  constructor <;> linarith only [l,v]

theorem early_floor (w : EarlyTwo a e h) :
    1/3 ≤ (leftOpen a h + leftOpen e h)/2 := by
  linarith only [allocation_bound w (1/2) (1/2)]

theorem early_region_iff :
    (∃ n : ℕ, ∃ p q r : Fin n → ℝ, EarlyTwo p q r ∧ leftOpen p r=x ∧ leftOpen q r=y) ↔
    0≤x ∧ 0≤y ∧ x≤1 ∧ y≤1 ∧ 1≤x+y+3*x*y := by
  constructor
  · rintro ⟨n,p,q,r,w,rfl,rfl⟩
    have a1 := left_range (fun i => (w.pos i).1) (fun i => (w.pos i).2.2)
      w.total.1 w.total.2.2
    have a2 := left_range (fun i => (w.pos i).2.1) (fun i => (w.pos i).2.2)
      w.total.2.1 w.total.2.2
    exact ⟨a1.1,a2.1,a1.2,a2.2,early_necessary w a1.1 a2.1⟩
  · rintro ⟨hx,hy,tx,ty,r⟩
    exact ⟨3,writeA,writeE,writeR x y,early_realization hx hy tx ty r⟩

end
end Relations
