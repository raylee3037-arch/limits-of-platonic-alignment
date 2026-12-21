import Routes
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform low level U, posterior p r under the public record r.
A contrast has mean zero under the uniform law. The bound is on the
squared maximal correlation, scaled to avoid denominators. -/
namespace Suspension
noncomputable section
open Finset
open scoped Classical
variable {U R : Type} [Fintype U] [Fintype R]

def Energy (μ : R → ℝ) (p : R → U → ℝ) (f : U → ℝ) :=
  ∑ r, μ r * (∑ u, p r u * f u)^2

def Below (μ : R → ℝ) (p : R → U → ℝ) (z : ℝ) :=
  ∀ f : U → ℝ, (∑ u, f u) = 0 → (Fintype.card U:ℝ) * Energy μ p f ≤ z * ∑ u, f u^2

def Few (q : U → ℝ) (b : ℕ) :=
  ∃ s : Finset U, s.card ≤ b ∧ ∀ u, u ∉ s → q u=0

theorem collision_cost {p : U → ℝ} {b : ℕ} (mass : ∑ u, p u=1) (k : Few p b) :
    1 ≤ (b:ℝ) * ∑ u, p u^2 := by
  obtain ⟨s,e,f⟩ := k
  have t : ∑ u ∈ s, p u = 1 :=
    (sum_subset (subset_univ s) (fun i _ h => f i h)).trans mass
  have a := sq_sum_le_card_mul_sum_sq (s:=s) (f:=p)
  rw [t,one_pow] at a
  have c : ∑ u ∈ s, p u^2 = ∑ u, p u^2 :=
    sum_subset (subset_univ s) (fun i _ h => by rw [f i h];norm_num)
  rw [c] at a
  exact a.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast e) (by positivity))

def spike (d u : U) : ℝ := (if u=d then (Fintype.card U:ℝ) else 0)-1

theorem spike_centered (d : U) : ∑ u, spike d u = 0 := by
  simp [spike,sum_sub_distrib]

theorem spike_norm (d : U) :
    ∑ u, (spike d u)^2=(Fintype.card U:ℝ)*(Fintype.card U-1:ℝ) := by
  let n : ℝ := Fintype.card U
  have a (u : U) : (spike d u)^2=(if u=d then n^2-2*n else 0)+1 := by
    by_cases h : u=d <;> simp [spike,h,n]
    ring
  simp only [a,sum_add_distrib]
  simp [n]
  ring

theorem spike_posterior (d : U) (q : U → ℝ) (mass : ∑ u, q u=1) :
    ∑ u, q u * spike d u = (Fintype.card U:ℝ)*q d-1 := by
  simp [spike,mul_sub,sum_sub_distrib,mul_ite,mass,mul_comm]

theorem posterior_norm (q : U → ℝ) (mass : ∑ u, q u=1) :
    ∑ d, ((Fintype.card U:ℝ)*q d-1)^2 =
       (Fintype.card U:ℝ)^2*(∑ d, q d^2) - Fintype.card U := by
  let n : ℝ := Fintype.card U
  have e (d : U) : (n*q d-1)^2=n^2*q d^2 - 2*n*q d +1 := by ring
  change (∑ d, (n*q d-1)^2) = n^2*_ - n
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,mass,sum_const,card_univ,
    nsmul_eq_mul,mul_one]
  dsimp [n]
  ring

theorem spike_trace (μ : R → ℝ) (p : R → U → ℝ) (rows : ∀ r, ∑ u, p r u=1) :
    (∑ d : U, Energy μ p (spike d)) =
      ∑ r, μ r * ((Fintype.card U:ℝ)^2*(∑ d, p r d^2)-Fintype.card U) := by
  unfold Energy
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp only [← mul_sum,spike_posterior _ _ (rows r),posterior_norm _ (rows r)]

theorem list_bound {μ : R → ℝ} {p : R → U → ℝ} {b : ℕ} {z : ℝ}
    (n0 : 0 < (Fintype.card U:ℝ)) (hμ : ∀ r, 0 ≤ μ r) (mass : ∑ r, μ r = 1)
    (rows : ∀ r, ∑ u, p r u=1) (k : ∀ r, Few (p r) b) (cap : Below μ p z) :
    (Fintype.card U:ℝ) ≤ b * (1+((Fintype.card U:ℝ)-1)*z) := by
  let n : ℝ := Fintype.card U
  have h (d : U) : Energy μ p (spike d) ≤ z*(n-1) := by
    have s := cap (spike d) (spike_centered d)
    rw [spike_norm, mul_left_comm z] at s
    exact le_of_mul_le_mul_left s n0
  have t : (∑ d : U, Energy μ p (spike d)) ≤ n*(z*(n-1)) := by
    calc
      _ ≤ ∑ _d : U, z*(n-1) := sum_le_sum (fun d _ => h d)
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]
  have r (v : R) : n*(n-(b:ℝ)) ≤ b*(n^2*(∑ d, p v d^2)-n) := by
    have a := collision_cost (rows v) (k v)
    linear_combination n^2 * a
  have low : n*(n-(b:ℝ)) ≤ b*∑ d : U, Energy μ p (spike d) := by
    rw [spike_trace μ p rows]
    calc
      _ = ∑ v, μ v * (n*(n-(b:ℝ))) := by rw [← sum_mul,mass,one_mul]
      _ ≤ ∑ v, μ v * (b*(n^2*(∑ d, p v d^2)-n)) :=
        sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (r v) (hμ v))
      _ = _ := by rw [mul_sum];apply sum_congr rfl;intro v _;rw [mul_left_comm]
  have hi := low.trans (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg b))
  change n ≤ (b:ℝ)*(1+(n-1)*z)
  apply le_of_mul_le_mul_left _ (show 0<n from n0)
  linear_combination hi

/-- Recover the support hypothesis directly from the live route, with
possible additional public refinements of the immediate message. -/
theorem few_from_route {X Y D A B : Type} [Fintype B] {answer : X → Y → D}
    (r : ExactRoute answer A B) (diff : Function.Injective answer)
    (digit : X → U) (a : A) (p : U → ℝ)
    (h : ∀ u, p u ≠ 0 → ∃ x b, digit x = u ∧ r.live x (a,b)) :
    Few p (Fintype.card B) := by
  refine ⟨_,posterior_support r diff digit a,?_⟩
  intro u hu
  by_contra hn
  exact hu (mem_filter.mpr ⟨mem_univ _,h u hn⟩)

end
end Suspension
