import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace ActiveID
noncomputable section
open Finset
open scoped Classical

/-! P and N are the two masses left after subtracting visible
deterministic energy at the promised endpoints, with P >= N.
Neither set of observations is assumed to identify the hidden rates. -/

theorem residual_bound {x y z : ℝ} (h : z^2 ≤ (1-x^2)*(1-y^2))
    (u : x*y ≤ 1) : |z| ≤ 1-x*y := by
  have hh : |z|^2 ≤ (1-x*y)^2 := by
    rw [sq_abs]
    nlinarith [sq_nonneg (x-y)]
  nlinarith [abs_nonneg z]

/-- Two bounded defects can close the gap iff their budgets cover it. -/
theorem residual_overlap {P N u v : ℝ} (hp : 0 ≤ P) (hn : 0 ≤ N) (order : N ≤ P)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∃ x y : ℝ, 0 ≤ x ∧ x ≤ u*P ∧ 0 ≤ y ∧ y ≤ v*N ∧ P-x=N+y) ↔
    P-N ≤ u*P+v*N := by
  constructor
  · rintro ⟨_,_,_,a,_,b,h⟩
    linarith
  · intro h
    by_cases e : P-N ≤ u*P
    · exact ⟨P-N,0,by linarith,e,le_rfl,mul_nonneg hv hn,by ring⟩
    · exact ⟨u*P,P-N-u*P,mul_nonneg hu hp,le_rfl,by linarith,by linarith,by ring⟩

/- A moment comparison uses one pair of nonnegative measures shared
by all pulse lengths. The argument works on an arbitrary set of rates.
Only the witness measures and the test have finite support. -/
variable {I J : Type} [Fintype J]

def pulseOverlap (φ : I → J → ℝ) (P N : ℝ) :=
  ∃ (s : Finset I) (u v : I → ℝ),
    (∀ i, 0 ≤ u i ∧ 0 ≤ v i) ∧
    (∑ i ∈ s, u i) = P ∧ (∑ i ∈ s, v i) = N ∧
    ∀ j, (∑ i ∈ s, (u i-v i) * φ i j) = P-N

theorem pulse_test (φ : I → J → ℝ) (p : J → ℝ) {P N : ℝ}
    (bounded : ∀ i, |∑ j, p j * φ i j| ≤ 1)
    (obs : pulseOverlap φ P N) :
    (P-N)*(∑ j, p j) ≤ P+N := by
  obtain ⟨s,u,v,pos,hp,hn,h⟩ := obs
  calc
    _ = ∑ j, (∑ i ∈ s, (u i-v i)*φ i j) * p j := by
      simp only [h,mul_sum]
    _ = ∑ i ∈ s, (u i-v i)*(∑ j, p j*φ i j) := by
      simp only [sum_mul,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ i ∈ s, (u i + v i) := by
      refine sum_le_sum fun i _ => ?_
      obtain ⟨a,b⟩ := abs_le.mp (bounded i)
      linarith [mul_le_mul_of_nonneg_left b (pos i).1,
                mul_le_mul_of_nonneg_left a (pos i).2]
    _ = _ := by rw [sum_add_distrib,hp,hn]

omit [Fintype J] in
theorem pulse_witness (φ : I → J → ℝ) (s : Finset I) (w : I → ℝ) {P N : ℝ}
    (order : N ≤ P) (unit : ∑ i ∈ s, w i = 1)
    (eval : ∀ j, (∑ i ∈ s, w i * φ i j) = 1)
    (budget : (P-N)*(∑ i ∈ s, |w i|) ≤ P+N) : pulseOverlap φ P N := by
  let A := ∑ i ∈ s, |w i|
  have hA : 0 < A := by
    have h := sum_le_sum (s := s) (fun (i : I) (_ : i ∈ s) => le_abs_self (w i))
    rw [unit] at h
    exact zero_lt_one.trans_le h
  let t := (P+N-(P-N)*A)/(2*A)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr budget) (by positivity)
  have tsum : t*A = (P+N-(P-N)*A)/2 := by
    dsimp [t]
    field_simp
  let u := fun i => ((P-N)/2)*(|w i|+w i)+t*|w i|
  let v := fun i => ((P-N)/2)*(|w i|-w i)+t*|w i|
  refine ⟨s,u,v,?_,?_,?_,?_⟩
  · intro i
    have hz : 0 ≤ (P-N)/2 := by linarith
    exact ⟨add_nonneg (mul_nonneg hz (by linarith [neg_le_abs (w i)])) (mul_nonneg ht (abs_nonneg _)),
           add_nonneg (mul_nonneg hz (sub_nonneg.mpr (le_abs_self _))) (mul_nonneg ht (abs_nonneg _))⟩
  · simp only [u,sum_add_distrib,← mul_sum,unit]
    change (P-N)/2*(A+1)+t*A=P
    rw [tsum]
    ring
  · simp only [v,sum_add_distrib,sum_sub_distrib,← mul_sum,unit]
    change (P-N)/2*(A-1)+t*A=N
    rw [tsum]
    ring
  · intro j
    calc
      _ = (P-N)*(∑ i ∈ s, w i * φ i j) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by dsimp [u,v]; ring
      _ = _ := by rw [eval,mul_one]

/-- A bounded test and matching interpolation weights certify both
directions, including the case of equality. -/
theorem pulse_iff (φ : I → J → ℝ) (s : Finset I) (w : I → ℝ) (p : J → ℝ)
    {P N : ℝ} (order : N ≤ P) (unit : ∑ i ∈ s, w i = 1)
    (eval : ∀ j, (∑ i ∈ s, w i * φ i j) = 1)
    (bounded : ∀ i, |∑ j, p j * φ i j| ≤ 1)
    (tight : (∑ i ∈ s, |w i|) = ∑ j, p j) :
    pulseOverlap φ P N ↔ (P-N)*(∑ j, p j) ≤ P+N := by
  refine ⟨pulse_test φ p bounded,fun h => pulse_witness φ s w order unit eval ?_⟩
  rw [tight]
  exact h

/-- Here m is covered mass, c the clean visible quadratic form,
and x the result after taking a linear combination of pulse lengths. -/
theorem pulse_sides {m c x A l h : ℝ} (ha : 1 ≤ A) (bound : |x-A*c| ≤ m-c) :
    (c ≤ l → x ≤ A*l + (m-l)) ∧ (h ≤ c → A*h-(m-h) ≤ x) := by
  obtain ⟨u,v⟩ := abs_le.mp bound
  constructor <;> intro <;> nlinarith

theorem pulse_single {P N r : ℝ} (hr : 0 < r) :
    (P-N)*(2/r-1) > P+N ↔ r*P < P-N := by
  rw [gt_iff_lt, mul_sub, mul_one, lt_sub_iff_add_lt, ← mul_div_assoc]
  constructor <;> intro h
  · rw [lt_div_iff₀ hr] at h
    linarith
  · rw [lt_div_iff₀ hr]
    linarith

/-- Specialization to two allowed pulses. Clamping gives exactly the
closed interval [0,1/2], including its two endpoints. -/
def halfFeatures (x : ℝ) (k : Fin 3) := (max 0 (min x (1/2)))^k.val

theorem two_pulses {P N : ℝ} (order : N ≤ P) :
    pulseOverlap halfFeatures P N ↔ (P-N)*17 ≤ P+N := by
  let s : Finset ℝ := {0,1/4,1/2}
  let w := fun x : ℝ => if x=0 then (3:ℝ) else if x=1/4 then -8 else 6
  let p := fun i : Fin 3 => if i=0 then (1:ℝ) else if i=1 then -16 else 32
  have unit : ∑ x ∈ s, w x = 1 := by norm_num [s,w]
  have ev : ∀ j, ∑ x ∈ s, w x * halfFeatures x j = 1 := by
    intro j
    fin_cases j <;> norm_num [s,w,halfFeatures,min_def,max_def]
  have bounded : ∀ x, |∑ j, p j * halfFeatures x j| ≤ 1 := by
    intro x
    let r := max 0 (min x (1/2))
    have h0 : 0 ≤ r := le_max_left _ _
    have h1 : r ≤ 1/2 := max_le (by norm_num) (min_le_right _ _)
    have he : |1 + -16*r + 32*r^2| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (4*r-1)]
    norm_num [Fin.sum_univ_three,p,halfFeatures]
    simpa only [r,neg_mul] using he
  have tight : ∑ x ∈ s, |w x| = ∑ j, p j := by norm_num [s,w,p,Fin.sum_univ_three]
  rw [pulse_iff halfFeatures s w p order unit ev bounded tight]
  norm_num [p,Fin.sum_univ_three]

theorem two_pulse_example (t : ℝ) (ht : t = (4720375:ℝ)/10000000) :
    ¬ pulseOverlap halfFeatures (1-(t-1/32)) (1-(t+1/32)) := by
  rw [two_pulses (by linarith),not_le]
  linarith

/-- A single setting gives only one power, here denoted by x on
[0,r]. A two-point witness suffices even at exact equality. -/
def oneFeature (r x : ℝ) (k : Fin 2) := (max 0 (min x r))^k.val

theorem one_pulse_iff {P N r : ℝ} (order : N ≤ P) (hr : 0 < r) (hr1 : r ≤ 1) :
    ¬ pulseOverlap (oneFeature r) P N ↔ r*P < P-N := by
  let s : Finset ℝ := {0,r}
  let w := fun x : ℝ => if x=0 then 1-1/r else 1/r
  let p := fun i : Fin 2 => if i=0 then (-1:ℝ) else 2/r
  have nz := hr.ne'
  have unit : ∑ x ∈ s, w x = 1 := by simp [s,w,nz,Ne.symm nz]
  have ev : ∀ j, ∑ x ∈ s, w x * oneFeature r x j = 1 := by
    intro j
    fin_cases j <;> simp [s,w,oneFeature,min_eq_left hr.le,max_eq_right hr.le,nz,Ne.symm nz]
  have bounded : ∀ x, |∑ j, p j * oneFeature r x j| ≤ 1 := by
    intro x
    let a := max 0 (min x r)
    have ha : 0 ≤ a := le_max_left _ _
    have hb : a ≤ r := max_le hr.le (min_le_right _ _)
    have low : 0 ≤ (2:ℝ)/r*a := by positivity
    have high : 2/r*a ≤ 2 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hr]
      linarith
    norm_num [Fin.sum_univ_two,p,oneFeature]
    change |-1 + 2/r*a| ≤ 1
    rw [abs_le]
    constructor <;> linarith
  have wt : 1-1/r ≤ 0 := by
    exact sub_nonpos.mpr (by rw [le_div_iff₀ hr]; linarith)
  have tight : ∑ x ∈ s, |w x| = ∑ j, p j := by
    simp [s,w,p,Fin.sum_univ_two,nz,Ne.symm nz,abs_of_pos hr]
    rw [abs_of_nonpos (show 1-r⁻¹ ≤ 0 by simpa using wt)]
    ring
  have value : ∑ j, p j = 2/r-1 := by simp [p,Fin.sum_univ_two];ring
  rw [pulse_iff (oneFeature r) s w p order unit ev bounded tight,not_le,value]
  exact pulse_single hr

/-- Joint comparison of the two pulse lengths. If opposite endpoint
moments differ by at most d on both responses, the separation in the
quadratic test cannot exceed 48*d. -/
theorem quadratic_distance {P N x y u v d : ℝ}
    (a : 1-16*x+32*y ≤ 17-17*P+P)
    (b : 17-17*N-N ≤ 1-16*u+32*v)
    (e : |x-u| ≤ d) (f : |y-v| ≤ d) :
    (P-N)*17-(P+N) ≤ 48*d := by
  linarith [(abs_le.mp e).2,(abs_le.mp f).1]

/-- Concrete feasible masses that attain the small separation in
both coordinates, with gaps of opposite signs. -/
theorem pulse_hard_pair :
    let l : ℝ := 35263/80000
    let h : ℝ := 40263/80000
    let s : ℝ := 71737/192000
    let d : ℝ := 263/1920000
    0 < s ∧ s < 1-l ∧ 0 < d ∧
      (h-l)*17-(2-l-h)=48*d ∧
      (l+s/2)-(h+(1-h)/4) = d ∧
      (h+(1-h)/16)-(l+s/4) = d := by
  norm_num

#print axioms pulse_hard_pair
#print axioms one_pulse_iff
#print axioms quadratic_distance
#print axioms two_pulses
#print axioms two_pulse_example
#print axioms residual_bound
#print axioms residual_overlap
#print axioms pulse_test
#print axioms pulse_witness
#print axioms pulse_iff
#print axioms pulse_sides
#print axioms pulse_single

end
end ActiveID
