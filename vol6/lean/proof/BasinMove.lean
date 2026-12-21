import BasinStep
/-! Recurrence and its bounded invariant domain. -/
namespace Stable
noncomputable section
variable {x : Scaled}

def advance (x : Scaled) : Scaled where
  s := x.s / growthQ x
  A := x.A * shrinkA x * (growthQ x)^3
  C := growthQ x * rawC x
  b := newRad x
  E := (growthQ x)^2 * rawE x
  l := (1-gainK x*x.s^2) * x.l

theorem advance_A (h : Basin x) : |(advance x).A| ≤ 3 := by
  obtain ⟨l,u⟩ := growthQ_bounds h
  obtain ⟨a,b⟩ := shrinkA_bounds h
  have v : |shrinkA x| ≤ 0.996 := abs_le.mpr ⟨by linarith,b⟩
  have t : |growthQ x| ≤ 1.000002 := abs_le.mpr ⟨by linarith,u⟩
  have j := pow_le_pow_left₀ (abs_nonneg _) t 3
  rw [← abs_pow] at j
  exact (cover_product (cover_product h.along v) j).trans (by norm_num)

theorem advance_E (h : Basin x) : 0.5 ≤ (advance x).E ∧ (advance x).E ≤ 1.5 := by
  obtain ⟨l,u⟩ := growthQ_bounds h
  obtain ⟨a,b⟩ := rawE_bounds h
  have c := mul_le_mul (pow_le_pow_left₀ zero_le_one l 2) a (by norm_num) (sq_nonneg _)
  have d := mul_le_mul (pow_le_pow_left₀ (by linarith) u 2) b (by linarith) (by norm_num)
  dsimp only [advance]
  constructor <;> linarith only [c,d]

theorem advance_l (h : Basin x) : |(advance x).l| ≤ (advance x).s := by
  have sp := h.pos
  have pl : 0 < growthQ x := by linarith [(growthQ_bounds h).1]
  obtain ⟨a,b⟩ := gainK_bounds h
  have k := mul_le_mul b (s2 h) (sq_nonneg _) (by norm_num)
  have w : 0 ≤ 1-gainK x*x.s^2 := by linarith
  have z : 0.03*x.s^6 ≤ gainK x*x.s^2 := by
    have r := mul_le_mul_of_nonneg_right (s4 h) (sq_nonneg x.s)
    linarith only [r,mul_le_mul_of_nonneg_right a (sq_nonneg x.s),sq_nonneg x.s]
  have g : growthQ x - 1 ≤ gainK x*x.s^2 := (growth_step h).2.trans z
  have sm : (1-gainK x*x.s^2)*growthQ x ≤ 1 := by
    nlinarith only [g,mul_le_mul_of_nonneg_left (growthQ_bounds h).1
      (show 0 ≤ gainK x*x.s^2 from mul_nonneg (by linarith) (sq_nonneg _))]
  dsimp only [advance]
  rw [abs_mul,abs_of_nonneg w,le_div_iff₀ pl]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.aux w) pl.le).trans
  linarith only [mul_le_mul_of_nonneg_right sm sp.le]

theorem advance_a_code (h : Basin x) :
    (advance x).s^3 * (advance x).A = x.s^3*x.A*shrinkA x := by
  have pp : 0 < growthQ x := by linarith [(growthQ_bounds h).1]
  dsimp only [advance]
  field_simp

theorem advance_c_code (h : Basin x) :
    (advance x).s * (advance x).C = x.s*rawC x := by
  have pp : 0 < growthQ x := by linarith [(growthQ_bounds h).1]
  dsimp only [advance]
  field_simp

theorem advance_basin (h : Basin x) : Basin (advance x) := by
  obtain ⟨l,u⟩ := growthQ_bounds h
  have pp : 0 < growthQ x := by linarith
  refine ⟨div_pos h.pos pp,?_,advance_A h,(newRad_bounds h).1,(newRad_bounds h).2,
      (advance_E h).1,(advance_E h).2,advance_l h,?_,?_⟩
  · dsimp only [advance]
    rw [div_le_iff₀ pp]
    linarith [h.slow]
  · rw [advance_a_code h,advance_c_code h]
    change _ + (newRad x)^2 + _ = _
    linarith only [newRad_sq h]
  dsimp only [advance]
  have k : (x.s/growthQ x)^2*((growthQ x)^2*rawE x) = x.s^2*rawE x := by
    field_simp
  rw [k,rawE_link h]
  ring

def advanceN (x : Scaled) : ℕ → Scaled
  | 0 => x
  | n+1 => advance (advanceN x n)

theorem basin_all (h : Basin x) (n : ℕ) : Basin (advanceN x n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact advance_basin ih


theorem step_size_growth (h : Basin x) :
    (1/x.s)^6 + 1/40 ≤ (1/(advance x).s)^6 := by
  have sp := h.pos
  have p := (growthQ_bounds h).1
  have f := one_add_mul_le_pow (show -2 ≤ growthQ x-1 by linarith) 6
  rw [add_sub_cancel] at f
  norm_num at f
  have b : 1 + x.s^6/40 ≤ (growthQ x)^6 := by
    linarith only [f,(growth_step h).1,show 0 ≤ x.s^6 by positivity]
  have eq : 1/(advance x).s = growthQ x/x.s := by
    have pp : 0 < growthQ x := by linarith
    dsimp only [advance]
    field_simp
  rw [eq,div_pow,div_pow,one_pow,le_div_iff₀ (by positivity : 0 < x.s^6),
      add_mul,div_mul_cancel₀ _ (by positivity : x.s^6 ≠ 0)]
  linarith only [b]

theorem growth_all (h : Basin x) (n : ℕ) :
    (1/x.s)^6 + n/40 ≤ (1/(advanceN x n).s)^6 := by
  induction n with
  | zero => simp [advanceN]
  | succ n ih =>
    have t := step_size_growth (basin_all h n)
    rw [advanceN,Nat.cast_succ]
    linarith

end
end Stable
