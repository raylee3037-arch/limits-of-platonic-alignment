import BasinBounds
/-! One update preserves the open-basin estimates. -/
namespace Stable
noncomputable section
variable {x : Scaled}

def radialMotion (x : Scaled) :=
  x.s^4 * x.A^2 * (1 - (shrinkA x)^2) - (rawC x - x.C)*(rawC x+x.C)

theorem radialMotion_bound (h : Basin x) : |radialMotion x| ≤ 0.0018 := by
  obtain ⟨l,u⟩ := shrinkA_bounds h
  obtain ⟨p,q⟩ := oldC_bounds h
  obtain ⟨a,b⟩ := rawC_bounds h
  have j : |x.s^4| ≤ 0.0016 := by rw [abs_of_nonneg (by positivity)];exact s4 h
  have k : |x.A^2| ≤ 9 := by rw [abs_pow];nlinarith [h.along,abs_nonneg x.A]
  have w : |1-(shrinkA x)^2| ≤ 0.02 := by rw [abs_le];constructor <;> nlinarith
  have v : |rawC x+x.C| ≤ 2.01 := by rw [abs_le];constructor <;> linarith
  rw [radialMotion]
  apply le_trans (abs_sub _ _)
  linarith only [cover_product (cover_product j k) w,cover_product (rawC_diff h) v]

theorem radial_input (h : Basin x) :
    0.95 ≤ 1-(x.s^3*x.A*shrinkA x)^2-(x.s*rawC x)^2 := by
  obtain ⟨l,u⟩ := shrinkA_bounds h
  obtain ⟨a,b⟩ := rawC_bounds h
  have j : |x.s^3| ≤ 0.008 := by
    rw [abs_of_nonneg (pow_nonneg h.pos.le _)]
    have p := pow_le_pow_left₀ h.pos.le h.slow 3
    norm_num at p ⊢
    exact p
  have k : |shrinkA x| ≤ 1 := by rw [abs_le];constructor <;> linarith
  have v : |rawC x| ≤ 1.001 := by rw [abs_le];constructor <;> linarith
  have s : |x.s| ≤ 0.2 := by rw [abs_of_pos h.pos];exact h.slow
  obtain ⟨r,t⟩ := abs_le.mp (cover_product (cover_product j h.along) k)
  obtain ⟨w,z⟩ := abs_le.mp (cover_product s v)
  nlinarith only [r,t,w,z]

theorem newRad_sq (h : Basin x) :
    (newRad x)^2 = 1-(x.s^3*x.A*shrinkA x)^2-(x.s*rawC x)^2 := by
  exact Real.sq_sqrt (by linarith [radial_input h])

theorem newRad_bounds (h : Basin x) : 0.97 ≤ newRad x ∧ newRad x ≤ 1 := by
  have p : 0 ≤ newRad x := Real.sqrt_nonneg _
  constructor
  · nlinarith only [p,newRad_sq h,radial_input h]
  nlinarith only [newRad_sq h,sq_nonneg (x.s^3*x.A*shrinkA x),sq_nonneg (x.s*rawC x)]

theorem radial_balance (h : Basin x) :
    (newRad x-x.b)*(newRad x+x.b) = x.s^2*radialMotion x := by
  unfold radialMotion
  linear_combination newRad_sq h - h.sphere

theorem radial_step (h : Basin x) : |(newRad x-x.b)/x.s^2| ≤ 0.001 := by
  have sp := h.pos
  have n := (newRad_bounds h).1
  have p : 0 < newRad x+x.b := by linarith [h.radial]
  have k : (newRad x-x.b)/x.s^2 = radialMotion x / (newRad x+x.b) := by
    rw [div_eq_div_iff (by positivity : x.s^2 ≠ 0) p.ne',mul_comm (radialMotion x)]
    exact radial_balance h
  rw [k,abs_div,abs_of_pos p,div_le_iff₀ p]
  linarith [radialMotion_bound h,h.radial]

theorem drift_CE (h : Basin x) :
    0.505 ≤ x.E+gainK x*changeC x ∧ x.E+gainK x*changeC x ≤ 1.493 := by
  obtain ⟨l,u⟩ := gainK_bounds h
  obtain ⟨a,b⟩ := adjust_bounds h
  obtain ⟨c,d⟩ := oldC_bounds h
  have kl : 0.009*0.91 ≤ gainK x*x.C :=
    mul_le_mul l c (by norm_num) (by linarith)
  have ku : gainK x*x.C ≤ 0.01*1 :=
    mul_le_mul u d (by linarith) (by norm_num)
  have w : gainK x*(1+x.s^2*x.C/x.b) ≤ 0.01*1.05 :=
    mul_le_mul u (by linarith) (by linarith) (by norm_num)
  have z : 0.009*1 ≤ gainK x*(1+x.s^2*x.C/x.b) :=
    mul_le_mul l (by linarith) (by norm_num) (by linarith)
  have e0 : 0 ≤ x.E := by linarith [h.first]
  unfold changeC
  constructor <;> linarith only [kl,ku,mul_le_mul_of_nonneg_left w e0,
    mul_le_mul_of_nonneg_left z e0,h.first,h.last]

theorem motion_correction (h : Basin x) :
    |gainK x*x.s^4*changeQ x*rawC x| ≤ 0.00005 := by
  obtain ⟨a,b⟩ := rawC_bounds h
  obtain ⟨l,u⟩ := gainK_bounds h
  obtain ⟨p,q⟩ := changeQ_bounds h
  have i : |gainK x| ≤ 0.01 := by rw [abs_le];constructor <;> linarith
  have j : |x.s^4| ≤ 0.0016 := by rw [abs_of_nonneg (by positivity)];exact s4 h
  have m : |changeQ x| ≤ 3 := by rw [abs_le];constructor <;> linarith
  have n : |rawC x| ≤ 1.001 := by rw [abs_le];constructor <;> linarith
  linarith only [cover_product (cover_product (cover_product i j) m) n]

def rawE (x : Scaled) :=
  x.E+gainK x*changeC x+(newRad x-x.b)/x.s^2-gainK x*x.s^4*changeQ x*rawC x

theorem rawE_link (h : Basin x) : x.s^2 * rawE x = newRad x-growthQ x*rawC x := by
  have sp := h.pos
  rw [rawE,mul_sub,mul_add,mul_div_cancel₀ _ (by positivity : x.s^2 ≠ 0),growthQ]
  have u : rawC x = x.b-x.s^2*x.E-gainK x*x.s^2*changeC x := by
    rw [rawC,h.link]
  rw [u]
  ring

theorem rawE_bounds (h : Basin x) : 0.503 ≤ rawE x ∧ rawE x ≤ 1.495 := by
  obtain ⟨a,b⟩ := drift_CE h
  obtain ⟨l,u⟩ := abs_le.mp (radial_step h)
  obtain ⟨p,q⟩ := abs_le.mp (motion_correction h)
  unfold rawE
  constructor <;> linarith only [a,b,l,u,p,q]

end
end Stable
