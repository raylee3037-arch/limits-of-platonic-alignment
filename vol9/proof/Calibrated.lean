import Slice

/-! Relative error is evaluated after normalizing each measured diagonal
entry. A second, uniform rescaling sharpens 1/(1-e²) to 1+e². -/
namespace Recall
noncomputable section
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

theorem diag_energy :
    (∑ a : I, ∑ b, ∑ c, (diag3 a b c)^2) = (Fintype.card I:ℝ) := by
  simp [diag3, eye3]

theorem scaled_distance (Z : I → I → I → ℝ) (d : ∀ i, Z i i i=1) (c : ℝ) :
    sqError (fun i j k => c * Z i j k) =
    (1-c)^2*(Fintype.card I:ℝ) + c^2 * sqError Z := by
  have each (i j k : I) :
      (diag3 i j k - c*Z i j k)^2 = (1-c)^2 * (diag3 i j k)^2 +
         c^2*(diag3 i j k - Z i j k)^2 := by
    by_cases a : i=j
    · subst j
      by_cases b : i=k
      · subst k; simp [diag3,eye3,d]
      · simp [diag3,eye3,b,mul_pow]
    · simp [diag3,eye3,a,mul_pow]
  unfold sqError
  simp only [each,sum_add_distrib,← mul_sum,diag_energy]

theorem measured_slice_bound {P Q R : I → I → ℝ}
    (p : OrthoKeep P) (q : OrthoKeep Q) (r : OrthoKeep R)
    (Z : I → I → I → ℝ) {s ε : ℝ}
    (d : ∀ i, Z i i i=1) (kill : tProd (projected P Q R) Z = 0)
    (ranks : missing P + missing Q + missing R ≤ s)
    (tolerance : sqError Z ≤ (Fintype.card I:ℝ)*ε^2) :
    (Fintype.card I:ℝ) ≤ s*(1+ε^2) := by
  let c := 1/(1+ε^2)
  have z : tProd (projected P Q R) (fun i j k => c * Z i j k) = 0 := by
    unfold tProd at *
    simp_rw [mul_left_comm (projected P Q R _ _ _) c,← mul_sum,kill,mul_zero]
  have h := distance_floor p q r _ z
  rw [scaled_distance Z d] at h
  have t : 0 < 1+ε^2 := by positivity
  have e : (1-c)^2*(Fintype.card I:ℝ) + c^2*((Fintype.card I:ℝ)*ε^2) =
      (Fintype.card I:ℝ) - (Fintype.card I:ℝ)/(1+ε^2) := by
    unfold c
    field_simp
    ring
  apply (div_le_iff₀ t).1
  linarith only [e,ranks,h,mul_le_mul_of_nonneg_left tolerance (sq_nonneg c)]

theorem cyclic_three_noise {e : ℝ} (h : (3:ℝ) ≤ 2*(1+e^2)) :
    1/2 ≤ e^2 := by linarith
end
end Recall
