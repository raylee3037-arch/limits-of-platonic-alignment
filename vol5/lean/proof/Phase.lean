import TimeRisk

/-! Exact optimization after reduction of the three-phase model to
the two squared principal sines. The zero-gap case is included. -/
namespace Platonic
noncomputable section
open scoped Classical

def phaseError (a b : ℝ) := 2 - (√(1-a)+√(1-b))
def phaseMax (t : ℝ) := if t ≤ 1 then 1-√(1-t) else 2-√(2-t)
def box (a b : ℝ) := 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1

theorem phase_low {a b t : ℝ} (x : box a b) (e : a+b ≤ t) (l : t ≤ 1) :
    phaseError a b ≤ 1-√(1-t) := by
  obtain ⟨ha,ha',hb,hb'⟩ := x
  have u : 0 ≤ 1-a := by linarith
  have v : 0 ≤ 1-b := by linarith
  have w : 0 ≤ 1-t := by linarith
  have p : √(1-t) ≤ √(1-a)*√(1-b) := by
    rw [← Real.sqrt_mul u]
    exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg ha hb])
  have q : 1+√(1-t) ≤ √(1-a)+√(1-b) := by
    rw [← sq_le_sq₀ (by positivity) (by positivity)]
    rw [add_sq,add_sq,Real.sq_sqrt w,Real.sq_sqrt u,Real.sq_sqrt v]
    linarith
  unfold phaseError
  linarith

theorem phase_high {a b t : ℝ} (x : box a b) (e : a+b ≤ t) (l : t ≤ 2) :
    phaseError a b ≤ 2-√(2-t) := by
  obtain ⟨_,ha,_,hb⟩ := x
  apply sub_le_sub_left
  rw [← sq_le_sq₀ (by positivity) (by positivity)]
  rw [add_sq,Real.sq_sqrt (sub_nonneg.mpr ha),Real.sq_sqrt (sub_nonneg.mpr hb),
    Real.sq_sqrt (sub_nonneg.mpr l)]
  nlinarith [mul_nonneg (Real.sqrt_nonneg (1-a)) (Real.sqrt_nonneg (1-b))]

theorem phase_sharp {t : ℝ} (l : 0 ≤ t) (h : t ≤ 2) :
    IsGreatest {z : ℝ | ∃ a b, box a b ∧ a+b ≤ t ∧ z = phaseError a b} (phaseMax t) := by
  unfold phaseMax
  split
  next e =>
    constructor
    · refine ⟨t,0,⟨l,e,le_rfl,by norm_num⟩,by simp,?_⟩
      simp [phaseError]
      ring
    rintro _ ⟨a,b,c,g,rfl⟩
    exact phase_low c g e
  next e =>
    constructor
    · refine ⟨1,t-1,?_,by linarith,?_⟩
      · unfold box;constructor
        · norm_num
        exact ⟨le_rfl,by linarith,by linarith⟩
      simp [phaseError,show 1-(t-1) = 2-t by ring]
    rintro _ ⟨a,b,c,g,rfl⟩
    exact phase_high c g h

def phaseBudget (ρ η : ℝ) := if ρ=0 then 2 else min 2 (η/ρ)

theorem phase_budget_iff {a b ρ η : ℝ} (x : box a b) (r : 0 ≤ ρ) (e : 0 ≤ η) :
    ρ * (a+b) ≤ η ↔ a+b ≤ phaseBudget ρ η := by
  have c : a+b ≤ 2 := by linarith only [x.2.1,x.2.2.2]
  unfold phaseBudget
  split
  next h => simp [h,e,c]
  next h =>
    rw [le_min_iff,and_iff_right c,le_div_iff₀ (lt_of_le_of_ne r (Ne.symm h)),mul_comm]

theorem phase_value {ρ η : ℝ} (r : 0 ≤ ρ) (e : 0 ≤ η) :
    IsGreatest {z : ℝ | ∃ a b, box a b ∧ ρ*(a+b) ≤ η ∧ z = phaseError a b}
      (phaseMax (phaseBudget ρ η)) := by
  have h : 0 ≤ phaseBudget ρ η ∧ phaseBudget ρ η ≤ 2 := by
    unfold phaseBudget
    split
    · norm_num
    exact ⟨le_min (by norm_num) (div_nonneg e r),min_le_left _ _⟩
  have k := phase_sharp h.1 h.2
  constructor
  · obtain ⟨a,b,u,p,v⟩ := k.1
    exact ⟨a,b,u,(phase_budget_iff u r e).mpr p,v⟩
  rintro z ⟨a,b,u,p,v⟩
  exact k.2 ⟨a,b,u,(phase_budget_iff u r e).mp p,v⟩

end
end Platonic
