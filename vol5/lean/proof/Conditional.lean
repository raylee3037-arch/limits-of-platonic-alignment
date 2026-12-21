import Spectrum
import Orbits

/-! A free learned predictor, with one encoder and positive context
probabilities. The conditional oracle is the identity-predictor problem
on two independent futures from the same context, divided by two. -/
namespace Platonic
noncomputable section
open Align Approx Function Finset
open scoped InnerProductSpace Classical
variable {X U A : Type} [Fintype X] [Fintype U] {m : ℕ}

def mean (p : X → ℝ) (f : X → Vec m) := ∑ y, p y • f y

def atom (p : X → ℝ) (f : X → Vec m) (z : Vec m) := ∑ y, p y * ‖f y-z‖^2

theorem atom_eq {p : X → ℝ} (hp : ∑ y, p y = 1) (f : X → Vec m) (z : Vec m) :
    atom p f z = (∑ y, p y * ‖f y‖^2) - 2 * ⟪mean p f,z⟫_ℝ + ‖z‖^2 := by
  simp only [atom,mean,norm_sub_sq_real,mul_add,mul_sub,sum_sub_distrib,sum_add_distrib,
    sum_inner,real_inner_smul_left,← sum_mul,hp,one_mul,mul_left_comm (p _) 2,← mul_sum]

theorem bias_variance {p : X → ℝ} (hp : ∑ y, p y = 1) (f : X → Vec m) (z : Vec m) :
    atom p f z = atom p f (mean p f) + ‖mean p f - z‖^2 := by
  rw [atom_eq hp,atom_eq hp,real_inner_self_eq_norm_sq,norm_sub_sq_real]
  ring

theorem atom_two {p : X → ℝ} (hp : ∑ y, p y = 1) (f : X → Vec m) :
    ∑ y, ∑ z, (p y*p z)*‖f y-f z‖^2 = 2 * atom p f (mean p f) := by
  have e : ∑ y, ∑ z, (p y*p z)*‖f y-f z‖^2 = ∑ z, p z * atom p f (f z) := by
    rw [sum_comm]
    simp only [atom,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e]
  simp only [bias_variance hp f (f _),mul_add,sum_add_distrib,← sum_mul,hp,one_mul]
  rw [two_mul]
  congr 1
  unfold atom
  exact sum_congr rfl fun _ _ => by rw [norm_sub_rev]

structure Forecast (U X A : Type) [Fintype U] [Fintype X] where
  ρ : U → ℝ
  pos : ∀ u, 0 < ρ u
  prob : ∑ u, ρ u = 1
  x : U → X
  action : U → A
  k : U → X → ℝ
  nn : ∀ u y, 0 ≤ k u y
  rows : ∀ u, ∑ y, k u y = 1

def future (d : Forecast U X A) (y : X) := ∑ u, d.ρ u * d.k u y

def twins (d : Forecast U X A) (y z : X) := ∑ u, d.ρ u * (d.k u y * d.k u z)

theorem twin_pairs (d : Forecast U X A) : PositivePairs (future d) (twins d) := by
  constructor
  · exact fun y z => sum_nonneg fun u _ => mul_nonneg (d.pos u).le
      (mul_nonneg (d.nn u y) (d.nn u z))
  · exact fun y z => sum_congr rfl fun _ _ => by rw [mul_comm (d.k _ y)]
  intro y
  unfold twins future
  rw [sum_comm]
  simp only [← mul_sum,d.rows,mul_one]

def token (d : Forecast U X A) (f : X → Vec m) (u : U) := (f (d.x u),d.action u)
def means (d : Forecast U X A) (f : X → Vec m) (u : U) := mean (d.k u) f
def Compatible (d : Forecast U X A) (f : X → Vec m) :=
  FactorsThrough (means d f) (token d f)

def predCost (d : Forecast U X A) (f : X → Vec m) (g : Vec m × A → Vec m) :=
  ∑ u, d.ρ u * atom (d.k u) f (g (token d f u))

theorem twins_cost (d : Forecast U X A) (f : X → Vec m) :
    positiveCost (twins d) f = 2 * ∑ u, d.ρ u * atom (d.k u) f (means d f u) := by
  simp only [positiveCost,twins,sum_mul,mul_assoc]
  conv_lhs => arg 2;ext y;rw [sum_comm]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro u _
  change (∑ y, ∑ z, _ ) = 2 * (d.ρ u * atom (d.k u) f (mean (d.k u) f))
  rw [mul_left_comm,← atom_two (d.rows u)]
  simp only [mul_sum,mul_assoc]

theorem prediction_split (d : Forecast U X A) (f : X → Vec m) (g : Vec m × A → Vec m) :
    predCost d f g = positiveCost (twins d) f / 2 +
      ∑ u, d.ρ u * ‖means d f u - g (token d f u)‖^2 := by
  rw [twins_cost,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),← sum_add_distrib]
  exact sum_congr rfl fun u _ => by rw [bias_variance (d.rows u),mul_add];rfl

theorem oracle_le (d : Forecast U X A) (f : X → Vec m) (g : Vec m × A → Vec m) :
    positiveCost (twins d) f / 2 ≤ predCost d f g := by
  rw [prediction_split]
  exact le_add_of_nonneg_right (sum_nonneg fun u _ => mul_nonneg (d.pos u).le (sq_nonneg _))

theorem prediction_equal (d : Forecast U X A) (f : X → Vec m) (g : Vec m × A → Vec m) :
    predCost d f g = positiveCost (twins d) f / 2 ↔
    ∀ u, means d f u = g (token d f u) := by
  rw [prediction_split,add_eq_left,sum_eq_zero_iff_of_nonneg
    (fun u _ => mul_nonneg (d.pos u).le (sq_nonneg _))]
  simp [ne_of_gt (d.pos _),sub_eq_zero]

theorem compatible_iff (d : Forecast U X A) (f : X → Vec m) :
    (∃ g, predCost d f g = positiveCost (twins d) f / 2) ↔ Compatible d f := by
  constructor
  · rintro ⟨g,h⟩
    have e := (prediction_equal d f g).mp h
    exact fun u v he => by rw [e,e,he]
  intro h
  exact ⟨extend (token d f) (means d f) (fun _ => 0),
    (prediction_equal _ _ _).mpr fun u => (FactorsThrough.extend_apply h (fun _ => 0) u).symm⟩

/-- Hitting the spectral lower bound requires compatibility in addition
to spectral optimality. A separate density argument determines the infimum. -/
theorem predictor_hits_iff (d : Forecast U X A) (t : Native X m) (h : t.π = twins d)
    (f : X → Vec m) : (White t.p f ∧ ∃ g, predCost d f g = positiveCost t.π t.base / 2) ↔
      Optimal t f ∧ Compatible d f := by
  rw [← compatible_iff]
  constructor
  · rintro ⟨w,g,e⟩
    have a := (native_attains t).2 f w
    have b := oracle_le d f g
    rw [← h,e] at b
    have c : positiveCost t.π f = positiveCost t.π t.base := by linarith
    exact ⟨⟨w,fun z hz => c.le.trans ((native_attains t).2 z hz)⟩,
      g,by rw [← h,c,e]⟩
  rintro ⟨a,g,e⟩
  have c := le_antisymm (a.2 t.base t.white) ((native_attains t).2 f a.1)
  exact ⟨a.1,g,by rw [e,← h,c]⟩

end
end Platonic
