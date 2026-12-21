import Probes
import Repeat

/-! Conditional delivery and polarized probes, in the one-sector scalar
formula. A deterministic extension is free exactly when the label is
settled in each positive-mass cell. Here p is a Bernoulli posterior. -/
namespace Suspension
noncomputable section
open Real Finset
variable {R X : Type} [Fintype R] [Fintype X]

def conditionalBill (μ p : R → ℝ) := ∑ r, μ r*binEntropy (p r)

theorem free_iff {μ p : R → ℝ} (nm : ∀ r, 0<μ r) (lo : ∀ r, 0≤p r) (hi : ∀ r, p r≤1) :
    conditionalBill μ p=0 ↔ ∀ r, p r=0 ∨ p r=1 := by
  unfold conditionalBill
  have h (i) : 0≤μ i*binEntropy (p i) :=
    mul_nonneg (nm i).le (binEntropy_nonneg (lo i) (hi i))
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => h i)]
  simp only [mem_univ,true_implies,mul_eq_zero,(nm _).ne',false_or,binEntropy_eq_zero]

def curvature (μ v : R → ℝ) := -(deriv (deriv (tap μ v)) 0)

theorem curvature_value (μ v : R → ℝ) : curvature μ v = ∑ r, μ r*(v r)^2 := by
  rw [curvature,(entropy_curvature _ _).deriv,neg_neg]

theorem add_probe (μ a b : R → ℝ) :
    curvature μ (fun r => a r+b r)-curvature μ (fun r => a r-b r) =
      4*∑ r, μ r*a r*b r := by
  rw [curvature_value,curvature_value,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

omit [Fintype R] in
/-- A squared-curvature test on the two logs, gated on the physical
event of repeating the action. Supplying this event is an analytical
extension. The controller need not receive future observations. -/
theorem paired_probe (μ : X → ℝ) (gate : X → Bool) (l r : X → R) (f g : R → ℝ) :
    curvature μ (fun i => if gate i then f (l i)+g (r i) else 0) -
      curvature μ (fun i => if gate i then f (l i)-g (r i) else 0) =
      4*∑ i, (if gate i then μ i*f (l i)*g (r i) else 0) := by
  rw [curvature_value,curvature_value,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  cases h : gate i <;> simp
  ring

/-- The upper and reverse lift bounds coincide after subtraction. -/
theorem height_sandwich (cost scale H : ℝ) (w G : R → ℝ)
    (upper : cost ≤ scale * ∑ r, w r*G r)
    (reverse : scale*((∑ r, w r)*H) ≤ cost+scale*(∑ r, w r*(H-G r))) :
    cost = scale * ∑ r, w r*G r := by
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at reverse
  linarith

theorem price_increment (scale : ℝ) (w before after : R → ℝ) :
    scale*(∑ r, w r*after r)-scale*(∑ r, w r*before r) =
       scale*∑ r, w r*(after r-before r) := by
  simp only [mul_sub,sum_sub_distrib]

end
end Suspension
