import BasinMove
import Law
/-! Per-iterate error bounds and a point in the interior. -/
namespace Stable
noncomputable section

def decode (x : Scaled) : Position := ⟨x.s^3*x.A, x.s*x.C, 1/x.s, x.l⟩

variable {x : Scaled} {t : ℝ}

theorem disk_eq (h : Basin x) : 1-(decode x).a^2-(decode x).c^2 = x.b^2 := by
  dsimp only [decode]
  linarith only [h.sphere]

theorem rad_eq (h : Basin x) : rad (decode x) = x.b := by
  rw [rad,disk_eq h, Real.sqrt_sq (by linarith [h.radial])]

theorem err_eq (h : Basin x) : (1/x.s)*(x.s*x.C)-x.b = -x.s^2*x.E := by
  have s := h.pos
  rw [h.link]; field_simp; ring

theorem small_a (h : Basin x) : |(decode x).a| ≤ 3*x.s^3 := by
  have sp := h.pos
  rw [decode,abs_mul,abs_of_pos (by positivity : 0 < x.s^3), mul_comm]
  exact mul_le_mul_of_nonneg_right h.along (by positivity)

theorem small_c (h : Basin x) : |(decode x).c| ≤ x.s := by
  obtain ⟨l,u⟩ := oldC_bounds h
  dsimp only [decode]
  rw [abs_of_nonneg (mul_nonneg h.pos.le (by linarith))]
  exact mul_le_of_le_one_right h.pos.le u

theorem basin_zone (h : Basin x) (ht : t^2 = 2) (tp : 0 < t) :
    zone t (decode x) := by
  have tp1 : 1.4 ≤ t := by nlinarith
  have tp2 : t ≤ 1.5 := by nlinarith
  have ta : |(decode x).a| ≤ 0.024 := by
    linarith only [small_a h,pow_le_pow_left₀ h.pos.le h.slow 3]
  have tc := cover_product (show |t| ≤ 1.5 by rwa [abs_of_pos tp]) ((small_c h).trans h.slow)
  have tb := mul_le_mul tp1 h.radial (by norm_num) tp.le
  unfold zone
  rw [disk_eq h,rad_eq h]
  refine ⟨by nlinarith [h.radial],?_,?_,?_,?_⟩
  · exact (abs_add_le _ _).trans_lt (by linarith)
  · exact (abs_sub _ _).trans_lt (by linarith)
  · linarith [(abs_le.mp ta).2]
  linarith [(abs_le.mp ta).1]

theorem small_cost (h : Basin x) (ht : t^2 = 2) (tp : 0 < t) :
    0 ≤ objective t (decode x) ∧ objective t (decode x) ≤ 2*x.s^2 := by
  have sp := h.pos
  have ap : (x.A)^2 ≤ 9 := by nlinarith [(abs_le.mp h.along).1,(abs_le.mp h.along).2]
  have ep : (x.E)^2 ≤ 2.25 := by nlinarith [h.first,h.last]
  have ll := pow_le_pow_left₀ (abs_nonneg _) h.aux 2
  have cc := pow_le_pow_left₀ (abs_nonneg _) (small_c h) 2
  rw [sq_abs] at ll cc
  dsimp only [decode] at cc
  have cf : (1-x.s)^2+x.s^2 ≤ 1 := by nlinarith [h.slow]
  have af := mul_le_mul cf ap (sq_nonneg _) zero_le_one
  have aterm : ((1/x.s-1)^2+1)*(x.s^3*x.A)^2 =
      x.s^4*(((1-x.s)^2+x.s^2)*x.A^2) := by field_simp
  rw [task_zone ht (basin_zone h ht tp),rad_eq h]
  dsimp only [chart,decode]
  constructor
  · positivity
  rw [err_eq h,aterm]
  have w : 0 ≤ x.s^4 := by positivity
  have s4b := mul_le_mul_of_nonneg_right (s2 h) (sq_nonneg x.s)
  linarith only [mul_le_mul_of_nonneg_left af w,mul_le_mul_of_nonneg_left ep w,cc,ll,s4b,
    sq_nonneg x.s]

theorem far_sign (h : Basin x) :
    1.95 ≤ D (decode x).a ∧ D (decode x).a ≤ 2 ∧
    (2-D (decode x).a)^2 ≤ 36*x.s^6 := by
  have a := small_a h
  have b := abs_nonneg (decode x).a
  unfold D
  exact ⟨by linarith [pow_le_pow_left₀ h.pos.le h.slow 3],by linarith,
    by linarith only [pow_le_pow_left₀ b a 2]⟩

theorem horizon (h : Basin x) (n : ℕ) : (n:ℝ)*(advanceN x n).s^6 ≤ 40 := by
  have s := (basin_all h n).pos
  have ineq : (n:ℝ)/40 ≤ (1/(advanceN x n).s)^6 := by
    linarith only [growth_all h n,show (0:ℝ) ≤ (1/x.s)^6 from by positivity]
  rw [div_pow,one_pow,le_div_iff₀ (by positivity)] at ineq
  linarith

theorem finite_rates (h : Basin x) (ht : t^2 = 2) (tp : 0 < t) (n : ℕ) :
    (n:ℝ)*(objective t (decode (advanceN x n)))^3 ≤ 320 ∧
    (n:ℝ)*(2-D (decode (advanceN x n)).a)^2 ≤ 1440 := by
  obtain ⟨a,b⟩ := small_cost (basin_all h n) ht tp
  have r := (far_sign (basin_all h n)).2.2
  have np : 0 ≤ (n:ℝ) := by positivity
  constructor
  · linarith only [horizon h n,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a b 3) np]
  linarith only [horizon h n,mul_le_mul_of_nonneg_left r np]

def seed : Scaled :=
  let r := Real.sqrt (1-0.012^2-0.16^2)
  ⟨1/6,2.592,0.96,r,36*(r-0.96),0.08⟩

theorem seed_basin : Basin seed ∧ decode seed = ⟨0.012,0.16,6,0.08⟩ := by
  let r := Real.sqrt (1-0.012^2-0.16^2)
  have rp : 0 ≤ r := Real.sqrt_nonneg _
  have rs : r^2 = 1-0.012^2-0.16^2 := Real.sq_sqrt (by norm_num)
  have rl : 0.987 < r := by nlinarith
  have ru : r < 0.988 := by nlinarith
  change Basin (⟨1/6,2.592,0.96,r,36*(r-0.96),0.08⟩) ∧ _
  constructor
  · constructor <;> norm_num <;> linarith
  ext <;> norm_num [seed,decode]

end
end Stable
