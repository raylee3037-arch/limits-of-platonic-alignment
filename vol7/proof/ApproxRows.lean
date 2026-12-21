import Exposure
/-! If the action may fail, receiving a list of b elements still
predicts the low level with high probability. Use both halves of the
list rather than discarding its complement. -/
namespace Suspension
noncomputable section
open Finset
open scoped Classical
variable {U R : Type} [Fintype U] [Fintype R]

theorem split_collision {p : U → ℝ} (t : Finset U) (mass : ∑ u, p u=1) :
    let n : ℝ := Fintype.card U
    let b : ℝ := t.card
    n*(n*(∑ u ∈ t, p u)-b)^2 ≤ b*(n-b)*(n^2*(∑ u, p u^2)-n) := by
  let n : ℝ := Fintype.card U
  let b : ℝ := t.card
  let s := univ \ t
  have card' : (s.card:ℝ) = n-b := by
    dsimp [s,n,b]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ _)]
  have a : (∑ u ∈ s, p u) = 1 - ∑ u ∈ t, p u :=
    eq_sub_of_add_eq ((sum_sdiff (subset_univ t)).trans mass)
  have e : (∑ u ∈ s, p u^2) = (∑ u, p u^2) - ∑ u ∈ t, p u^2 :=
    eq_sub_of_add_eq (sum_sdiff (subset_univ t))
  have h₁ : (∑ u ∈ t, p u)^2 ≤ b * ∑ u ∈ t, p u^2 :=
    sq_sum_le_card_mul_sum_sq (s:=t) (f:=p)
  have h₂ := sq_sum_le_card_mul_sum_sq (s:=s) (f:=p)
  rw [a,e,card'] at h₂
  have hn : 0≤n-b := card' ▸ Nat.cast_nonneg s.card
  have hb : 0≤b := Nat.cast_nonneg t.card
  change n*(n*(∑ u ∈ t, p u)-b)^2 ≤ b*(n-b)*(n^2*(∑ u, p u^2)-n)
  linear_combination (n^2*(n-b)) * h₁ + (n^2*b) * h₂

theorem average_square {μ : R → ℝ} (nn : ∀ r, 0≤μ r) (sum : ∑ r, μ r=1)
    (f : R → ℝ) : (∑ r, μ r*f r)^2 ≤ ∑ r, μ r*(f r)^2 := by
  let a := ∑ r, μ r*f r
  have v : 0 ≤ ∑ r, μ r * (f r-a)^2 :=
    sum_nonneg fun r _ => mul_nonneg (nn r) (sq_nonneg _)
  have e (r) : μ r*(f r-a)^2=μ r*(f r)^2-2*a*(μ r*f r)+μ r*a^2 := by ring
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,sum] at v
  dsimp [a] at *
  linarith

theorem approximate_list {μ : R → ℝ} {p : R → U → ℝ} {b : ℕ} {z q : ℝ}
    (n0 : 0 < (Fintype.card U:ℝ)) (nb : (b:ℝ) ≤ Fintype.card U)
    (nn : ∀ r, 0≤ μ r) (sum : ∑ r, μ r=1)
    (rows : ∀ r, ∑ u, p r u=1) (t : R → Finset U) (large : ∀ r, (t r).card = b)
    (hit : q ≤ ∑ r, μ r*(∑ u ∈ t r, p r u)) (useful : (b:ℝ) ≤ Fintype.card U * q)
    (cap : Below μ p z) :
    let n : ℝ := Fintype.card U
    (n*q-b)^2 ≤ b*(n-b)*(n-1)*z := by
  let n : ℝ := Fintype.card U
  let f := fun r => n * (∑ u ∈ t r, p r u) - (b:ℝ)
  have a : n*q-b ≤ ∑ r, μ r*f r := by
    have k : (∑ r, μ r*f r) = n*(∑ r, μ r*(∑ u ∈ t r, p r u))-(∑ r, μ r)*b := by
      rw [mul_sum,sum_mul,← sum_sub_distrib]
      apply sum_congr rfl
      intro r _
      dsimp [f]
      ring
    rw [k,sum,one_mul]
    linarith [mul_le_mul_of_nonneg_left hit (show 0 ≤ n from n0.le)]
  have h := (pow_le_pow_left₀ (sub_nonneg.mpr useful) a 2).trans (average_square nn sum f)
  have price : 0 ≤ (b:ℝ)*(n-b) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr nb)
  have low : n*(n*q-b)^2 ≤ (b:ℝ)*(n-b)*∑ d : U, Energy μ p (spike d) := by
    rw [spike_trace μ p rows]
    refine (mul_le_mul_of_nonneg_left h n0.le).trans ?_
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro r _
    rw [mul_left_comm n (μ r),mul_left_comm ((b:ℝ)*(n-b)) (μ r)]
    apply mul_le_mul_of_nonneg_left _ (nn r)
    simpa only [large] using split_collision (t r) (rows r)
  have h' (d : U) : Energy μ p (spike d) ≤ z*(n-1) := by
    have g := cap (spike d) (spike_centered d)
    rw [spike_norm,mul_left_comm z] at g
    exact le_of_mul_le_mul_left g n0
  have high : (∑ d : U, Energy μ p (spike d)) ≤ n*(z*(n-1)) := by
    calc
      _ ≤ ∑ _d : U, z*(n-1) := sum_le_sum fun d _ => h' d
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]
  change (n*q-b)^2 ≤ b*(n-b)*(n-1)*z
  apply le_of_mul_le_mul_left _ n0
  linear_combination low + (b*(n-b))*high

end
end Suspension
