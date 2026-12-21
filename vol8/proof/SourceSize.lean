import Before
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-! The conditional masses of the two shared symbols come from the
nonempty subsets of a two-outcome external source. -/
namespace Relations
noncomputable section

def seedMass (q a : ℝ) := a=q ∨ a=1-q ∨ a=1

def binarySeed (x : ℝ) :=
  ∃ q a b : ℝ, 0<q ∧ q≤1/2 ∧ seedMass q a ∧ seedMass q b ∧
    x=1-2*bothMass a q ∧ bothMass a q=bothMass b (1-q)

variable {q a b x : ℝ}

theorem seed_mass_range (hq : 0<q) (hp : q≤1/2) (u : seedMass q a) :
    0 < a ∧ a≤1 := by
  rcases u with rfl|rfl|rfl <;> constructor <;> linarith

theorem seed_cross (hq : 0<q) (hp : q≤1/2) (u : seedMass q a) (v : seedMass q b)
    (e : bothMass a q=bothMass b (1-q)) :
    a*q*(b+(1-q))=b*(1-q)*(a+q) := by
  have ca := (seed_mass_range hq hp u).1
  have cb := (seed_mass_range hq hp v).1
  exact (div_eq_div_iff (by linarith) (by linarith)).mp e

theorem seed_lower (z : binarySeed x) :
    x=1/3 ∨ x=Real.sqrt 2 - 1 ∨ (1/2≤x ∧ x<1) := by
  obtain ⟨q,a,b,hq,hp,u,v,rfl,e⟩ := z
  rcases hp.eq_or_lt with rfl|l
  · rcases u with rfl|rfl|rfl <;> norm_num [bothMass]
  have hp : q≤1/2 := l.le
  have h := seed_cross hq hp u v e
  have ca := seed_mass_range hq hp u
  have cb := seed_mass_range hq hp v
  have w : b<a := by
    by_contra! z
    linarith only [h,mul_pos (mul_pos ca.1 cb.1)
      (show 0<1-2*q by linarith),mul_nonneg (mul_pos hq (show 0<1-q by linarith)).le
        (sub_nonneg.mpr z)]
  rcases u with u|u|u <;> rcases v with v|v|v <;> subst a <;> subst b
  all_goals try linarith only [hq,w,l]
  · right;right
    simp only [bothMass,sub_add_cancel,div_one]
    constructor
    · nlinarith [sq_nonneg (2*q-1)]
    · nlinarith
  · exfalso
    have z : q^2*q=0 := by linarith only [h]
    exact (mul_pos (sq_pos_of_pos hq) hq).ne' z
  · right;left
    have z : (1-q)*(q^2+2*q-1)=0 := by linarith only [h]
    have root := (mul_eq_zero.mp z).resolve_left (by linarith)
    have rad : Real.sqrt 2=1+q := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by linarith)]
      nlinarith
    rw [rad,add_sub_cancel_left]
    unfold bothMass
    field_simp
    linarith

theorem seed_pair_path (hx : 1/2≤x) (tx : x<1) : binarySeed x := by
  let t := Real.sqrt (2*x-1)
  have t1 : t^2=2*x-1 := Real.sq_sqrt (by linarith)
  have t2 : 0≤t := Real.sqrt_nonneg _
  have t3 : t<1 := by nlinarith
  let p := (1-t)/2
  have p0 : 0<p := by unfold p;linarith
  have p1 : p≤1/2 := by unfold p;linarith
  refine ⟨p,1-p,p,p0,p1,Or.inr (Or.inl rfl),Or.inl rfl,?_,?_⟩
  · simp only [bothMass,sub_add_cancel,div_one]
    unfold p
    nlinarith
  · unfold bothMass
    rw [mul_comm,add_comm]

theorem seed_range : binarySeed x ↔ x=1/3 ∨ x=Real.sqrt 2 - 1 ∨ (1/2≤x ∧ x<1) := by
  refine ⟨seed_lower,?_⟩
  rintro (rfl|rfl|⟨hx,tx⟩)
  · exact ⟨1/2,1,1,by norm_num,le_rfl,Or.inr (Or.inr rfl),Or.inr (Or.inr rfl),
      by norm_num [bothMass],by norm_num [bothMass]⟩
  · let p := Real.sqrt 2 - 1
    have t1 : (p+1)^2=2 := by simp [p]
    have t0 : 0 ≤ p+1 := by simp [p]
    have p0 : 0<p := by nlinarith
    have p1 : p≤1/2 := by nlinarith
    refine ⟨p,1,1-p,p0,p1,Or.inr (Or.inr rfl),Or.inr (Or.inl rfl),?_,?_⟩
    · change p=1-2*bothMass 1 p
      unfold bothMass
      field_simp
      nlinarith
    · have c : 0<1-p := by linarith
      apply (div_eq_div_iff (by linarith) (by linarith)).mpr
      linear_combination (1-p)*t1
  · exact seed_pair_path hx tx

end
end Relations
