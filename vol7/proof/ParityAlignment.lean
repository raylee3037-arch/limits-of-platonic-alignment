import ParityLog
/-! Coupled sign sensor. Real population loss, registration across all
branches, an exact binary test and the finite capacity threshold. -/
namespace Suspension
noncomputable section
open Finset Align Approx Platonic
open scoped Classical InnerProductSpace

theorem phase_axis_bound (x : Digit) : |phaseSix x 0|≤2 := by
  have u : 1≤√(2:ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg (2:ℝ)]
  have h := axis_band x
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at h
  nlinarith [abs_nonneg (phaseSix x 0)]

theorem parity_positive (i j : Digit) {x y : ℝ} (a : |x|≤1) (b : |y|≤1) :
    0 < (1+1/8*⟪phaseSix i,phaseSix j⟫_ℝ) +
       (1/64*x*y + 1/48*(phaseSix i 0*y+x*phaseSix j 0)) := by
  have e : |x*y|≤1 := by rw [abs_mul]; simpa using mul_le_mul a b (abs_nonneg _) zero_le_one
  have f (w : Digit) (z : ℝ) (hz : |z|≤1) : |phaseSix w 0*z|≤2 := by
    rw [abs_mul]
    simpa using mul_le_mul (phase_axis_bound w) hz (abs_nonneg _) (by norm_num)
  linarith [(abs_le.mp e).1,(abs_le.mp (f i y b)).1,(abs_le.mp (f j x a)).1,six_legal i j]

variable {G Y : Type} [Fintype Y] {d r p : ℕ}
variable {q : G → Y → Bits d → ℝ} {w : G → Y → ℝ}
def ParityAligned (c : Bits d → G) (q : G → Y → Bits d → ℝ) (w : G → Y → ℝ) :=
  GoodFeedback (settingPrice c w) (settingShift c q w) (1/8) (1/64) (1/48)

theorem parity_shift (v : ProbePost q w r) (c : Bits d → G) (z : Readouts c w) :
    |settingShift c q w z|≤1 := by
  unfold settingShift
  have h := signal_cap (v.nn (c z.1.1) z.1.2) (v.total _ _) z.1.1
  rw [abs_le]
  constructor <;> nlinarith

theorem parity_bit (hd : 0<d) (v : ProbePost q w r) (u : UniformWord q w)
    (c : Bits d → G) :
    ParityAligned c q w ↔ curvature (settingPrice c w) (settingShift c q w)=0 := by
  have positive (x y) :
      0≤recordPairs (settingPrice c w) (settingShift c q w) (1/8) (1/64) (1/48) x y := by
    simp only [recordPairs,coupledPairs,phasePairs,Function.comp_apply,← mul_add]
    exact (mul_pos (mul_pos (mul_pos (sixth_pos x.1) (setting_pos hd x.2))
      (mul_pos (sixth_pos y.1) (setting_pos hd y.2)))
      (parity_positive x.1 y.1 (parity_shift v c x.2) (parity_shift v c y.2))).le
  unfold ParityAligned
  rw [feedback_iff (setting_pos hd) (read_total hd v c) (read_center v u c)
      (by norm_num) (by norm_num) (by norm_num) positive,curvature_value]
  constructor
  · intro h
    simp [h]
  exact fun h => quad_zero (setting_pos hd) _ h

theorem parity_exact (hd : 0<d) (v : ProbePost q w r) (u : UniformWord q w)
    (c : Bits d → G) :
    ParityAligned c q w ↔ totalResidual c q w=0 := by
  rw [parity_bit hd v u,read_charge v,div_eq_zero_iff]
  simp [(mode_mass hd).ne']

theorem parity_lower [Fintype G] [Nonempty Y] (hd : 0<d)
    (v : ProbePost q w r) (u : UniformWord q w) {c : Bits d → G}
    (cap : Fintype.card G≤2^p) (good : ParityAligned c q w) : d≤r*2^p :=
  residual_zero_width v c ((parity_exact hd v u c).mp good) cap

theorem parity_attainment (G : Type) [Fintype G] [Nonempty G] (hd : 0<d) (cap : r≤d) :
    ∃ (H : G → Finset (Fin d)) (c : Bits d → G), (∀ g, (H g).card=r) ∧
      (∀ g, (univ.filter fun y => tagLawBits (H g) y≠0).card=2^(d-r)) ∧
      (ParityAligned c (fun g => cubeLaw (H g)) (fun g => tagLawBits (H g)) ↔
        d≤r*Fintype.card G) := by
  obtain ⟨H,c,z,t,v⟩ := coordinate_attains G cap
  refine ⟨H,c,z,t,?_⟩
  rw [parity_exact hd (coordinate_post z) (uniform_bits H)]
  constructor
  · intro h
    rw [h,add_zero] at v
    have e := (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective
      (show (2:ℝ)^0=(2:ℝ)^(d-r*Fintype.card G) by simpa using v)
    omega
  intro h
  rw [Nat.sub_eq_zero_of_le h,pow_zero] at v
  linarith

/-- Every eligible release is tested on one alphabet including all the
question transcripts. A deterministic coordinate strategy suffices. -/
theorem probe_bits_iff (hd : 0<d) (cap : r≤d) :
    (∃ (c : Bits d → Fin (2^p)) (q : Fin (2^p) → Bits d → Bits d → ℝ)
       (w : Fin (2^p) → Bits d → ℝ), ProbePost q w r ∧ UniformWord q w ∧
       (∀ g, (univ.filter fun y => w g y≠0).card=2^(d-r)) ∧
       ParityAligned c q w) ↔ d≤r*2^p := by
  constructor
  · rintro ⟨c,q,w,v,u,_,good⟩
    exact parity_lower hd v u (by simp) good
  intro h
  obtain ⟨H,c,t,z,s⟩ := parity_attainment (Fin (2^p)) hd cap
  exact ⟨c,_,_,coordinate_post t,uniform_bits H,z,s.mpr (by simpa using h)⟩
end
end Suspension
