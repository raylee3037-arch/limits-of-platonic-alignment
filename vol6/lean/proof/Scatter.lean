import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

/-! Independent seed distributions. This identity can be applied to raw
or bounded labelled Gram matrices viewed as vectors. -/
namespace Stable
noncomputable section
open Finset
open scoped InnerProductSpace
variable {I J E : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def average (p : I → ℝ) (F : I → E) := ∑ i, p i • F i
def energy (p : I → ℝ) (F : I → E) := ∑ i, p i * ‖F i‖^2
def scatter (p : I → ℝ) (F : I → E) :=
  ∑ i, p i * ‖F i - average p F‖^2

theorem weighted_gap (p : I → ℝ) (hp : ∑ i, p i = 1)
    (F : I → E) (y : E) :
    ∑ i, p i * ‖F i - y‖^2 = energy p F - 2*⟪average p F,y⟫_ℝ + ‖y‖^2 := by
  have h : ∑ i, p i * ‖y‖^2 = ‖y‖^2 := by rw [← sum_mul,hp,one_mul]
  have k : ∑ i, p i * (2 * ⟪F i,y⟫_ℝ) = 2*⟪average p F,y⟫_ℝ := by
    simp only [average,sum_inner,real_inner_smul_left,mul_sum]
    exact sum_congr rfl (fun i _ => by ring)
  simp only [norm_sub_sq_real,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,h,k,energy]

theorem scatter_identity (p : I → ℝ) (hp : ∑ i, p i = 1) (F : I → E) :
    scatter p F = energy p F - ‖average p F‖^2 := by
  rw [scatter,weighted_gap p hp,real_inner_self_eq_norm_sq]
  ring

theorem scatter_nn (p : I → ℝ) (nn : ∀ i, 0 ≤ p i) (F : I → E) :
    0 ≤ scatter p F := sum_nonneg (fun i _ => mul_nonneg (nn i) (sq_nonneg _))

theorem independent_scatter (p : I → ℝ) (q : J → ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1) (F : I → E) (G : J → E) :
    (∑ j, q j * ∑ i, p i * ‖F i-G j‖^2) =
       ‖average p F-average q G‖^2 + scatter p F + scatter q G := by
  have h : ∑ j, q j * energy p F = energy p F := by rw [← sum_mul,hq,one_mul]
  have k : ∑ j, q j * (2 * ⟪average p F,G j⟫_ℝ) = 2*⟪average p F,average q G⟫_ℝ := by
    rw [show average q G = ∑ i, q i • G i from rfl,inner_sum,mul_sum]
    exact sum_congr rfl (fun i _ => by rw [real_inner_smul_right];ring)
  simp_rw [weighted_gap p hp]
  rw [scatter_identity p hp,scatter_identity q hq,norm_sub_sq_real]
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,h,k]
  unfold energy
  ring

end
end Stable
