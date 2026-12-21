import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One coordinate of real-arithmetic AdamW at zero decay.  The step with
zero-based index n uses moments after n+1 gradients.  No bound on gradients,
loss, or rate of change of the gradients enters the calculation. -/
namespace Stable
noncomputable section

def adamFirst (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => 0.9 * adamFirst g n + 0.1 * g n

def adamSecond (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => 0.999 * adamSecond g n + 0.001 * (g n)^2

def adamMean (g : ℕ → ℝ) (n : ℕ) := adamFirst g (n+1) / (1 - 0.9^(n+1))
def adamEnergy (g : ℕ → ℝ) (n : ℕ) := adamSecond g (n+1) / (1 - 0.999^(n+1))
def adamDirection (g : ℕ → ℝ) (ε : ℝ) (n : ℕ) :=
  adamMean g n / (Real.sqrt (adamEnergy g n) + ε)

theorem adam_second_nn (g : ℕ → ℝ) (n : ℕ) : 0 ≤ adamSecond g n := by
  induction n with
  | zero => simp [adamSecond]
  | succ n ih => rw [adamSecond]; positivity

theorem adam_two_terms {x y w C : ℝ} (hw : 0 ≤ w) (hc : 0 ≤ C) (hx : x^2 ≤ C*w) :
    (x+y)^2 ≤ (C+10) * (w+y^2/10) := by
  rcases hc.eq_or_lt with h | h
  · subst C
    have e : x = 0 := by nlinarith
    rw [e]
    linarith
  apply le_of_mul_le_mul_left _ h
  linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ C+10 by positivity),
    sq_nonneg (10*x-C*y)]

/-- Geometric sum before bias correction. The ratio 30/37 is 0.9² / 0.999. -/
theorem adam_raw_bound (g : ℕ → ℝ) (n : ℕ) :
    (adamFirst g n)^2 ≤ (370/7) * (1 - (30/37)^n) * adamSecond g n := by
  induction n with
  | zero => simp [adamFirst, adamSecond]
  | succ n ih =>
    have hc : 0 ≤ 1 - (30/37 : ℝ)^n :=
      sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    have hv := adam_second_nn g n
    have z := adam_two_terms (x := 0.9 * adamFirst g n) (y := 0.1 * g n)
      (w := 0.999 * adamSecond g n) (C := (30/37)*(370/7)*(1 - (30/37)^n))
      (by positivity) (by positivity) (by linarith only [ih])
    rw [adamFirst, adamSecond, pow_succ (30/37 : ℝ) n]
    linarith only [z]

theorem adam_bias_bound (n : ℕ) :
    (1 - (30/37 : ℝ)^n) * (1 - 0.999^n) ≤ (1 - 0.9^n)^2 := by
  have h : (30/37 : ℝ)^n * 0.999^n = (0.9^n)^2 := by
    rw [← mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have u : 2 * (0.9 : ℝ)^n ≤ (30/37)^n + 0.999^n := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [h, sq_nonneg ((30/37 : ℝ)^n - 0.999^n)]
  linarith only [u, h]

theorem adam_energy_nn (g : ℕ → ℝ) (n : ℕ) : 0 ≤ adamEnergy g n := by
  exact div_nonneg (adam_second_nn g (n+1))
    (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))

theorem adam_corrected_bound (g : ℕ → ℝ) (n : ℕ) :
    (adamMean g n)^2 ≤ (370/7) * adamEnergy g n := by
  have ha : 0 < 1 - (0.9 : ℝ)^(n+1) :=
    sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n))
  have hb : 0 < 1 - (0.999 : ℝ)^(n+1) :=
    sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n))
  rw [adamMean, adamEnergy, div_pow, ← mul_div_assoc,
    div_le_div_iff₀ (pow_pos ha 2) hb]
  have v := adam_second_nn g (n+1)
  linarith only [mul_le_mul_of_nonneg_right (adam_raw_bound g (n+1)) hb.le,
    mul_le_mul_of_nonneg_right (adam_bias_bound (n+1)) v]

theorem adam_direction_bound (g : ℕ → ℝ) {ε : ℝ} (he : 0 < ε) (n : ℕ) :
    |adamDirection g ε n| ≤ 7.3 := by
  have v := adam_energy_nn g n
  have b : |adamMean g n| ≤ 7.3 * Real.sqrt (adamEnergy g n) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, Real.sq_sqrt v]
    linarith only [v, adam_corrected_bound g n]
  rw [adamDirection, abs_div, abs_of_pos (show 0 < Real.sqrt (adamEnergy g n) + ε by
    positivity), div_le_iff₀ (by positivity)]
  linarith only [b, he]

end
end Stable
