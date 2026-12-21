import Bit
/-! Integrate the per-public-cell cost and invert the two finite gain
thresholds. Probabilities may be arbitrary real numbers. -/
namespace Recall
noncomputable section
open Finset Real
variable {Y S : Type} [Fintype Y] [Fintype S]

def releasedEnergy (w : Y → ℝ) (p r : Y → S → ℝ) :=
  ∑ y, w y * (∑ s, p y s * r y s)^2

def privateEnergy (w : Y → ℝ) (p r : Y → S → ℝ) :=
  ∑ y, w y * ∑ s, p y s * (r y s)^2

def billBits (w : Y → ℝ) (p : Y → S → ℝ) :=
  (∑ y, w y * ent (p y)) / log 2

theorem energy_budget (w : Y → ℝ) (p r : Y → S → ℝ)
    (hw : ∀ y, 0 ≤ w y) (hp : ∀ y s, 0 ≤ p y s)
    (norm : ∀ y, ∑ s, p y s=1) (bnd : ∀ y s, |r y s| ≤ 1) :
    privateEnergy w p r ≤ releasedEnergy w p r + billBits w p := by
  have h := sum_le_sum (s:=univ) (fun y _ => mul_le_mul_of_nonneg_left
    (private_variance (p y) (r y) (hp y) (norm y) (bnd y)) (hw y))
  simp only [mul_left_comm (w _) (log 2),← mul_sum,mul_sub,sum_sub_distrib] at h
  apply sub_le_iff_le_add'.mp
  apply (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).2
  unfold privateEnergy releasedEnergy
  linarith only [h]

theorem private_threshold {δ z h g cost : ℝ}
    (h0 : 0 ≤ h) (energy : z ≤ δ+h)
    (gain : cost*g^2 ≤ z) :
    max 0 (cost*g^2-δ) ≤ h := by exact max_le h0 (by linarith)

theorem threshold_attained {δ g cost : ℝ} (hδ : 0 ≤ δ) (uδ : δ ≤ 1)
    (cap : cost*g^2 ≤ 1) :
    ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+y+z=1 ∧
      x=δ ∧ y=max 0 (cost*g^2-δ) ∧ cost*g^2 ≤ x+y := by
  let y := max 0 (cost*g^2-δ)
  have a : 0 ≤ y := le_max_left _ _
  have b : cost*g^2-δ ≤ y := le_max_right _ _
  have c : y ≤ 1-δ := max_le (by linarith) (by linarith)
  exact ⟨δ,y,1-δ-y,hδ,a,by linarith,by ring,rfl,rfl,by linarith⟩

theorem two_D_iff {z g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1/4) (hz : 0 ≤ z) :
    g ≤ min (1/4) (√(z/8)) ↔ 8*g^2 ≤ z := by
  rw [le_min_iff, and_iff_right g1,← sq_le_sq₀ g0 (sqrt_nonneg _),
    sq_sqrt (by positivity)]
  constructor <;> intro h <;> linarith

theorem two_R_or_three_D_iff {z g : ℝ} (g0 : 0 ≤ g) (hz : 0 ≤ z) :
    g ≤ √(z/16) ↔ 16*g^2 ≤ z := by
  rw [← sq_le_sq₀ g0 (sqrt_nonneg _),sq_sqrt (by positivity)]
  constructor <;> intro h <;> linarith

theorem actual_two_price (w : Y → ℝ) (p r : Y → S → ℝ) {δ g : ℝ}
    (hw : ∀ y, 0 ≤ w y) (hp : ∀ y s, 0 ≤ p y s)
    (norm : ∀ y, ∑ s, p y s=1) (bnd : ∀ y s, |r y s| ≤ 1)
    (leak : releasedEnergy w p r ≤ δ)
    (nonneg : 0 ≤ billBits w p) (g0 : 0 ≤ g)
    (gain : g ≤ √(privateEnergy w p r / 16)) :
    max 0 (16*g^2-δ) ≤ billBits w p := by
  have hz : 0 ≤ privateEnergy w p r :=
    sum_nonneg (fun y _ => mul_nonneg (hw y) (sum_nonneg (fun s _ =>
      mul_nonneg (hp y s) (sq_nonneg _))))
  exact private_threshold nonneg
    ((energy_budget w p r hw hp norm bnd).trans (add_le_add_left leak _))
    ((two_R_or_three_D_iff g0 hz).1 gain)

theorem four_example :
    max 0 (8*(1/8:ℝ)^2-0)=1/8 ∧ max 0 (16*(1/8:ℝ)^2-0)=1/4 := by norm_num

end
end Recall
