-- From study 015, selected lemmas for 016.
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite log and collision inequalities. Natural logs, including the entropy
tangent used for sequentially exposed archives. Zero weights are allowed. -/
namespace Release
noncomputable section
open Finset Real
variable {I : Type} [Fintype I]

def ent (p : I → ℝ) := -∑ i, p i * log (p i)
def coll (p : I → ℝ) := ∑ i, (p i)^2

theorem log_tangent {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    log x - log t ≤ x / t - 1 := by
  rw [← log_div hx.ne' ht.ne']
  exact log_le_sub_one_of_pos (div_pos hx ht)

theorem weighted_log_bound (p x : I → ℝ) {t : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 < p i → 0 < x i)
    (ht : 0 < t) (mean : ∑ i, p i * x i ≤ (∑ i, p i)*t) :
    ∑ i, p i * log (x i) ≤ (∑ i, p i) * log t := by
  have step (i : I) : p i * log (x i) - p i * log t ≤
      p i * x i / t - p i := by
    rcases (hp i).eq_or_lt with h|h
    · rw [← h]; simp
    · have e := mul_le_mul_of_nonneg_left (log_tangent (hx i h) ht) (hp i)
      rwa [mul_sub,mul_sub,mul_one,← mul_div_assoc] at e
  have h := sum_le_sum (s:=univ) (fun i _ => step i)
  simp only [sum_sub_distrib, div_eq_mul_inv, ← sum_mul] at h
  have e := (div_le_iff₀ ht).2 mean
  rw [div_eq_mul_inv] at e
  linarith

theorem entropy_from_collision (p : I → ℝ) {c : ℝ}
    (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (hc : 0 < c) (ub : coll p ≤ c) : -log c ≤ ent p := by
  have h := weighted_log_bound p p hp (fun _ h => h) hc (by
    simpa only [total, one_mul, coll, sq] using ub)
  rw [total, one_mul] at h
  exact neg_le_neg h

theorem archive_step (p : I → ℝ) {C : ℝ} (hp : ∀ i, 0 ≤ p i)
    (total : ∑ i, p i = 1) (hC : 0 ≤ C)
    (bound : 32 * coll p ≤ 1 + 30*C) :
    5 * log 2 - log (1 + 30*C) ≤ ent p := by
  have h := entropy_from_collision p hp total
    (show 0 < (1+30*C)/32 by positivity) (by linarith)
  rw [log_div (by positivity) (by norm_num), show (32:ℝ)=2^5 by norm_num, log_pow] at h
  norm_num at h
  linarith

theorem entropy_chain {J : Type} [Fintype J] (p : I → ℝ) (q : I → J → ℝ)
    (norm : ∀ i, ∑ j, q i j = 1) :
    ent (fun a : I × J => p a.1 * q a.1 a.2) =
    ent p + ∑ i, p i * ent (q i) := by
  have step (i : I) (j : J) :
      p i * q i j * log (p i * q i j) =
      q i j * (p i * log (p i)) + p i * (q i j * log (q i j)) := by
    by_cases a : p i = 0
    · simp [a]
    by_cases b : q i j = 0
    · simp [b]
    rw [log_mul a b]; ring
  unfold ent
  rw [Fintype.sum_prod_type]
  simp only [step, sum_add_distrib, ← sum_mul, ← mul_sum, norm, one_mul, mul_neg,
    sum_neg_distrib, neg_add]

theorem log_average_supply (p a v : I → ℝ) {L : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (ha : ∀ i, 0 < a i) (hv : ∀ i, 0 < v i) (hL : 0 < L)
    (bill : ∑ i, p i * (a i * v i) ≤ L) :
    ∑ i, p i * log (v i) ≤ log L - ∑ i, p i * log (a i) := by
  have h := weighted_log_bound p (fun i => a i*v i) hp
    (fun i _ => mul_pos (ha i) (hv i)) hL (by simpa only [hn,one_mul] using bill)
  simp only [hn,one_mul,fun i => log_mul (ha i).ne' (hv i).ne', mul_add, sum_add_distrib] at h
  linarith

end
end Release
