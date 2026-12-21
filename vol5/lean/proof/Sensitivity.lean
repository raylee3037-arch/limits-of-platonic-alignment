import Phase
import Mathlib.Tactic.LinearCombination

/-! Scalar core of the sharp four-symbol bound. The final recurrence
records the accumulation of prediction errors over pruning steps. -/
namespace Platonic
noncomputable section

/-- Let r be the positive root of beta*(1-r^2)=L*r. The unresolved
prediction component has magnitude at least beta*b-L*c if positive. -/
theorem gain_lower {β L r b c e : ℝ}
    (hp : 0 < β) (hr : 0 ≤ r) (hr' : r ≤ 1) (hb : 0 ≤ b)
    (root : β*(1-r^2)=L*r) (lip : β*b ≤ L*c+e) :
    (β*r)^2*(b^2+c^2) ≤ (β*c)^2+e^2 := by
  have p : β*r*b ≤ (1-r^2)*(β*c)+r*e := by
    calc
      _ = r*(β*b) := by ring
      _ ≤ r*(L*c+e) := mul_le_mul_of_nonneg_left lip hr
      _ = _ := by linear_combination -c * root
  have q := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hp.le hr) hb) p 2
  have a : 0 ≤ 1-r^2 := by nlinarith
  have h := mul_nonneg a (sq_nonneg (e-r*β*c))
  linarith only [h,q]

theorem gain_witness {β L r b : ℝ} (h : β*(1-r^2)=L*r)
    (unit : b^2+(r*b)^2=1) :
    (β*(r*b))^2+(β*b-L*(r*b))^2 = (β*r)^2 := by
  have e : β*b-L*(r*b) = β*r^2*b := by linear_combination b * h
  rw [e]
  linear_combination β^2*r^2 * unit

/-- Actual within-pair errors give the required budget inequality,
without assuming any choice of the predictor at the other two inputs. -/
theorem gain_obstruction {β L r a b c e δ : ℝ}
    (hp : 0 < β) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (root : β*(1-r^2)=L*r) (unit : a^2+b^2+c^2=1)
    (lip : β*|b| ≤ L*|c|+e) (loss : (β*c)^2+e^2 ≤ δ) :
    (β*r)^2*(1-a^2) ≤ δ := by
  have q := gain_lower hp hr hr' (abs_nonneg b) root lip
  rw [sq_abs,sq_abs,show (β*|c|)^2 = (β*c)^2 by rw [mul_pow,mul_pow,sq_abs]] at q
  rw [show 1-a^2 = b^2+c^2 by linarith]
  exact q.trans loss

theorem gain_rate {d : ℕ} {a : ℕ → ℝ} {C L ε : ℝ}
    (c : 1 ≤ C) (l : 0 ≤ L) (e : 0 ≤ ε) (t : a 0 ≤ C*ε)
    (step : ∀ j < d, a (j+1) ≤ C*((1+L)*a j+ε)) :
    a d ≤ (2*C)^d*(1+L)^d*C*ε := by
  have cp : 0 < C := by linarith
  induction d with
  | zero => simpa using t
  | succ n ih =>
    specialize ih (fun j h => step j (by omega))
    have p := one_le_pow₀ (show 1 ≤ 2*C by linarith) (n := n)
    have q := one_le_pow₀ (show 1 ≤ 1+L by linarith) (n := n)
    have x := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le p q) c
    have y : ε ≤ (1+L)*((2*C)^n*(1+L)^n*C*ε) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left e (one_le_mul_of_one_le_of_one_le (by linarith) x)
    refine (step n (by omega)).trans ?_
    calc
      _ ≤ C*((1+L)*((2*C)^n*(1+L)^n*C*ε)+(1+L)*((2*C)^n*(1+L)^n*C*ε)) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left ih (by linarith)) y) cp.le
      _ = _ := by rw [pow_succ,pow_succ];ring

end
end Platonic
