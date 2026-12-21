import Information
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Sum

/-! Conditional spectral and unconditional arithmetic parts of collinear
pricing, and the relative-error bound from a three-leg projection. -/
namespace Recall
open Finset Real

theorem time_gap {n : ℝ} (hn : 1 < n) :
    2 * √n < n+1 := by
  have s := Real.sq_sqrt (show 0 ≤ n by linarith)
  have ne : √n - 1 ≠ 0 := by
    intro e
    have h : √n=1 := by linarith
    rw [h] at s
    nlinarith
  nlinarith only [s,sq_pos_of_ne_zero ne]

structure Collinear (n : ℝ) where
  left : ℝ
  right : ℝ
  direct : ℝ
  restricted : ℝ
  diagonal : ℝ
  priceLeft : left = √n
  priceRight : right = √n
  sumRule : direct = left + right
  localMap : restricted ≤ direct
  shared : diagonal = n+1

theorem spectrum_test {n : ℝ} (h : 1 < n) (v : Collinear n) :
    v.restricted ≤ 2*√n ∧ v.restricted < v.diagonal := by
  have q := v.localMap
  rw [v.sumRule,v.priceLeft,v.priceRight,← two_mul] at q
  exact ⟨q,by rw [v.shared]; exact q.trans_lt (time_gap h)⟩

theorem projection_loss {k s x y z e r : ℝ}
    (charge : x+y+z ≤ s) (survive : k-x-y-z ≤ r)
    (project : r ≤ e) : k - s ≤ e := by linarith

theorem robust_channel_count {k ε e s : ℝ} (tolerance : e ≤ k*ε^2)
    (projection : k-s ≤ e) :
    k*(1-ε^2) ≤ s := by linarith

theorem edge_choice {n : ℝ} (hn : 1 ≤ n) (j k : ℕ) :
    n^(min j k) ≤ (√n)^(j+k) := by
  have hs : 1 ≤ √n := by simpa using Real.sqrt_le_sqrt hn
  have e : n^(min j k) = (√n)^(2*(min j k)) := by
    rw [pow_mul,Real.sq_sqrt (by linarith)]
  rw [e]
  exact pow_le_pow_right₀ hs (by omega)

theorem edge_sum {n : ℝ} (hn : 1 ≤ n) (l : ℕ) :
    (∑ j ∈ range (l+1), (l.choose j : ℝ) * n^(min j (l-j))) ≤
    (2*√n)^l := by
  calc
    _ ≤ ∑ j ∈ range (l+1), (l.choose j : ℝ) * (√n)^l := by
      apply sum_le_sum
      intro j hj
      have h := edge_choice hn j (l-j)
      rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))] at h
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [← sum_mul,← Nat.cast_sum,Nat.sum_range_choose,mul_pow]
      norm_num

theorem time_tensor_power {n k ε cost : ℝ} (hn : 1 ≤ n) (l : ℕ)
    (proj : k-cost ≤ k*ε^2)
    (slices : cost ≤ ∑ j ∈ range (l+1), (l.choose j : ℝ) * n^(min j (l-j))) :
    k*(1-ε^2) ≤ (2*√n)^l :=
  (robust_channel_count le_rfl proj).trans (slices.trans (edge_sum hn l))

theorem constant_block (a : ℝ) (l : ℕ) :
    (∑ j ∈ range (l+1), (l.choose j : ℝ)*a^j) = (1+a)^l := by
  rw [add_comm (1:ℝ) a, add_pow]
  apply sum_congr rfl
  intro i _
  rw [one_pow,mul_one,mul_comm]

theorem mixed_edge_norm {x y z w : ℝ}
    (h : x^2+y^2=1) (g : z^2+w^2=1) :
    (x*w+y*z)^2 ≤ 1 := by
  have e : (x*w+y*z)^2 + (x*z-y*w)^2 = (x^2+y^2)*(z^2+w^2) := by ring
  rw [h,g] at e
  nlinarith only [e,sq_nonneg (x*z-y*w)]

theorem four_state_gain_window :
    (1/4:ℝ)^2 < 1/10 ∧ (1/10:ℝ) ≤ 1/4 ∧
    (1/8:ℝ)^3 < (1/10:ℝ)^2 ∧ (1/10:ℝ)^2 ≤ (1/8:ℝ)^2 := by norm_num

end Recall
