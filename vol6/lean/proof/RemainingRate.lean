import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith

/-! A pathwise certificate at an arbitrary checkpoint. The finite version
also applies to schedules of infinite total mass. Summability is explicit
in every statement that uses a real infinite sum. -/
namespace Stable
noncomputable section
open Finset Metric

def rateSpent (α : ℕ → ℝ) (t n : ℕ) : ℝ := ∑ i ∈ range n, α (t+i)

variable {E : Type*} [PseudoMetricSpace E] {x : ℕ → E} {K : ℝ} {α : ℕ → ℝ}

theorem rate_spent_mono (ha : ∀ i, 0 ≤ α i) (t : ℕ) {n N : ℕ} (hn : n ≤ N) :
    rateSpent α t n ≤ rateSpent α t N := by
  exact sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun i _ _ => ha (t+i))

theorem rate_spent_le_tail (ha : ∀ i, 0 ≤ α i) {t : ℕ}
    (hs : Summable (fun i => α (t+i))) (n : ℕ) :
    rateSpent α t n ≤ ∑' i, α (t+i) :=
  hs.sum_le_tsum (range n) (fun i _ => ha (t+i))

theorem rate_path_length (step : ∀ i, dist (x i) (x (i+1)) ≤ K * α i) (t n : ℕ) :
    dist (x t) (x (t+n)) ≤ K * rateSpent α t n := by
  induction n with
  | zero => simp [rateSpent]
  | succ n ih =>
    have s : rateSpent α t (n+1) = rateSpent α t n + α (t+n) := sum_range_succ _ _
    rw [s, mul_add, ← Nat.add_assoc]
    exact (dist_triangle _ (x (t+n)) _).trans (add_le_add ih (step _))

/-- A necessary cost for a hit, including a closed tolerance tube of radius r. -/
theorem rate_needed_to_hit (step : ∀ i, dist (x i) (x (i+1)) ≤ K * α i)
    {t n : ℕ} {S : Set E} {r : ℝ} (hit : infDist (x (t+n)) S ≤ r) :
    infDist (x t) S ≤ r + K * rateSpent α t n :=
  infDist_le_infDist_add_dist.trans (add_le_add hit (rate_path_length step t n))

theorem rate_prefix_exclusion (step : ∀ i, dist (x i) (x (i+1)) ≤ K * α i)
    (hk : 0 ≤ K) (ha : ∀ i, 0 ≤ α i) {t N : ℕ} {S : Set E} {r : ℝ}
    (short : r + K * rateSpent α t N < infDist (x t) S) :
    ∀ n ≤ N, r < infDist (x (t+n)) S := by
  intro n hn
  exact lt_of_not_ge fun hit => short.not_ge ((rate_needed_to_hit step hit).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (rate_spent_mono ha t hn) hk)))

/-- The lower bound is uniform, including along subsequences of later times. -/
theorem remaining_rate_margin (step : ∀ i, dist (x i) (x (i+1)) ≤ K * α i)
    (hk : 0 ≤ K) (ha : ∀ i, 0 ≤ α i) {t : ℕ} (hs : Summable (fun i => α (t+i)))
    (S : Set E) (n : ℕ) :
    infDist (x t) S - K * (∑' i, α (t+i)) ≤ infDist (x (t+n)) S := by
  have h := rate_needed_to_hit (t := t) (n := n) (S := S) step le_rfl
  exact sub_le_iff_le_add.mpr (h.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (rate_spent_le_tail ha hs n) hk)))

theorem remaining_rate_exclusion (step : ∀ i, dist (x i) (x (i+1)) ≤ K * α i)
    (hk : 0 ≤ K) (ha : ∀ i, 0 ≤ α i) {t : ℕ} (hs : Summable (fun i => α (t+i)))
    {S : Set E} {r : ℝ} (short : r + K * (∑' i, α (t+i)) < infDist (x t) S) :
    ∀ n, r < infDist (x (t+n)) S :=
  fun n => (lt_sub_iff_add_lt.mpr short).trans_le (remaining_rate_margin step hk ha hs S n)

theorem remaining_rate_no_hit (step : ∀ i, dist (x i) (x (i+1)) ≤ K * α i)
    (hk : 0 ≤ K) (ha : ∀ i, 0 ≤ α i) {t : ℕ} (hs : Summable (fun i => α (t+i)))
    {S : Set E} (short : K * (∑' i, α (t+i)) < infDist (x t) S) :
    ∀ n, x (t+n) ∉ S := by
  intro n hn
  have h := remaining_rate_exclusion step hk ha hs (S := S) (r := 0)
    (by simpa using short) n
  exact h.ne' (infDist_zero_of_mem hn)

end
end Stable
