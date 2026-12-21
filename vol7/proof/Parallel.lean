import ApproxRows
import Stability

/-! Operating a single aperture with N address components. Contrasts of
order d acquire the d-th power of the persistence in the independent
model. A joint refresh only contributes a single factor. -/
namespace Suspension
noncomputable section

def orbitPower (b d : ℕ) := (1+((b:ℝ)-1)*(-1/5:ℝ)^d)/b

theorem higher_contrast (d : ℕ) (h : 2≤d) : (-1/5:ℝ)^d ≤ 1/25 := by
  have t := pow_le_pow_of_le_one (show 0≤(1/5:ℝ) by norm_num) (by norm_num) h
  calc
    _ ≤ |(-1/5:ℝ)^d| := le_abs_self _
    _ = (1/5:ℝ)^d := by rw [abs_pow];norm_num
    _ ≤ _ := by norm_num at t ⊢;exact t

theorem orbit_separate (d : ℕ) (h : 1≤d) :
    (3/4:ℝ)^d * orbitPower 2 d ≤ 3/10 := by
  rcases h.eq_or_lt with e|e
  · subst d;norm_num [orbitPower]
  have t := pow_le_pow_of_le_one (show 0≤(3/4:ℝ) by norm_num) (by norm_num)
    (show 2≤d from e)
  have v : orbitPower 2 d ≤ 13/25 := by
    unfold orbitPower
    push_cast
    linarith [higher_contrast d e]
  linarith [mul_le_mul_of_nonneg_left v (show 0≤(3/4:ℝ)^d by positivity)]

theorem orbit_failure :
    (3/4:ℝ) * orbitPower 2 1 = 3/10 ∧
    (3/4:ℝ)^2 * orbitPower 2 2 = 117/400 ∧
    (3/4:ℝ) * orbitPower 2 2 = 39/100 ∧ (3/8:ℝ)<39/100 := by
  norm_num [orbitPower]

theorem orbit_three (d : ℕ) (h : 1≤d) : (3/4:ℝ)*orbitPower 3 d ≤ 27/100 := by
  rcases h.eq_or_lt with e|e
  · subst d;norm_num [orbitPower]
  unfold orbitPower
  push_cast
  linarith [higher_contrast d e]

theorem clique_margin {q k h : ℝ} (x : 0<h) (y : k<q) :
    3/4*((1-(q-k)/h)/2) < 3/8 := by
  linarith [div_pos (sub_pos.mpr y) x]

theorem degree_spare (n : ℕ) (h : 6≤n) : 3*n*6^n < 10^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n k ih =>
    rw [pow_succ,pow_succ]
    have a := Nat.mul_le_mul_right (6^n) (show 3*(n+1)*6≤10*(3*n) by omega)
    nlinarith

theorem collective_pair_lower {D z : ℝ} (n : 36≤D)
    (low : (D*(1-12/1000)-2)^2 ≤ 2*(D-2)*(D-1)*z) :
    7/20 < 3/4*z := by
  have p : 0<2*(D-2)*(D-1) := by
    exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  apply lt_of_mul_lt_mul_left _ p.le
  nlinarith [sq_nonneg (D-36)]

theorem collective_obstruction {k : ℝ} (lo : 7/20 < k) (hi : k < 3/8) :
    0 < (2/1000)*(3/8-k) ∧ (2/1000)*(3/8-k) ≤ 1/20000 ∧
    1/1000 < tilt (2/1000) := by
  refine ⟨by linarith,by linarith,?_⟩
  convert private_witness (e:=1/1000) (by norm_num) (by norm_num) using 2
  norm_num

theorem one_private_fails {z : ℝ}
    (low : (6*(1-12/1000)-1)^2 ≤ 1*(6-1)*(6-1)*z) :
    3/8 < 3/4*z := by linarith

theorem uniform_allowance {k : ℝ} (lo : 3/16≤k) (hi : k≤3/10) :
    2*tilt ((1/20000)/(3/8-k)) ≤ 1/1000 ∧ 3/8-k ≤ k := by
  have z : 0<3/8-k := by linarith
  have r : (1/20000)/(3/8-k) ≤ 1 := by rw [div_le_iff₀ z];linarith
  rw [invert_pair r (by norm_num),div_le_iff₀ z]
  constructor <;> linarith

end
end Suspension
