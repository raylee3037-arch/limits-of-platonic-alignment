import Mixture

/-! A finite mixture of conditionally independent views with d states has
at most d-1 units of centered agreement. This is a necessary test even
when exact agreement is not the question. -/
namespace Align
noncomputable section
open Finset
open scoped InnerProductSpace
variable {C J K : Type} [Fintype C] [Fintype J] [Fintype K] {m : ℕ}

def mixtureError (w : C → ℝ) (r : C → J → ℝ) (t : C → K → ℝ)
    (f : C → J → Vec m) (g : C → K → Vec m) (Q : Rotation m) :=
  ∑ c, w c * ∑ j, r c j * ∑ k, t c k * ‖f c j - Q (g c k)‖^2

theorem inner_means (r : J → ℝ) (t : K → ℝ) (f : J → Vec m) (g : K → Vec m)
    (Q : Rotation m) :
    ⟪mean r f,Q (mean t g)⟫_ℝ = ∑ j, r j * ∑ k, t k * ⟪f j,Q (g k)⟫_ℝ := by
  simp only [mean,map_sum,map_smul,sum_inner,real_inner_smul_left,inner_sum,
    real_inner_smul_right]
  rw [sum_comm]
  simp only [mul_sum,mul_left_comm]

theorem block_energy {r : J → ℝ} {t : K → ℝ} (hr : Weights r) (ht : Weights t)
    (f : J → Vec m) (g : K → Vec m) (Q : Rotation m) :
    (∑ j, r j * ∑ k, t k * ‖f j - Q (g k)‖^2) =
      (∑ j, r j * ‖f j‖^2) + (∑ k, t k * ‖g k‖^2) -
        2 * ⟪mean r f,Q (mean t g)⟫_ℝ := by
  have e (j : J) : (∑ k, t k * ‖f j - Q (g k)‖^2) =
      ‖f j‖^2 + (∑ k, t k * ‖g k‖^2) - 2 * ∑ k, t k * ⟪f j,Q (g k)⟫_ℝ := by
    simp only [norm_sub_sq_real,Q.norm_map,mul_add,mul_sub,sum_add_distrib,
      sum_sub_distrib,mul_left_comm (t _) 2,← sum_mul,← mul_sum,ht.total]
    ring
  simp only [e,inner_means,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,
    mul_left_comm (r _) 2,← sum_mul,← mul_sum,hr.total,one_mul]

variable {w : C → ℝ} {r : C → J → ℝ} {t : C → K → ℝ}
    {f : C → J → Vec m} {g : C → K → Vec m}

theorem component_bound (hw : Weights w) (hr : ∀ c, Weights (r c)) (ht : ∀ c, Weights (t c))
    (hf : White (marginal w r) (Function.uncurry f))
    (hg : White (marginal w t) (Function.uncurry g)) (Q : Rotation m) (c : C) :
    w c * ⟪mean (r c) (f c),Q (mean (t c) (g c))⟫_ℝ ≤ 1-w c := by
  have e := mul_nonneg (hw.pos c)
    (sq_nonneg ‖mean (r c) (f c) - Q (mean (t c) (g c))‖)
  rw [norm_sub_sq_real,Q.norm_map] at e
  linarith [mean_limit hw hr hf c,mean_limit hw ht hg c]

theorem marginal_energy (hf : White (marginal w r) (Function.uncurry f)) :
    (∑ c, w c * ∑ j, r c j * ‖f c j‖^2) = (m : ℝ) := by
  rw [← white_energy hf,Fintype.sum_prod_type]
  simp only [marginal,Function.uncurry,mul_sum,mul_assoc]

/-- For a total squared mismatch R, a conditionally independent explanation
must have at least m+1-R/2 latent states. -/
theorem mixture_bound (hw : Weights w) (hr : ∀ c, Weights (r c)) (ht : ∀ c, Weights (t c))
    (hf : White (marginal w r) (Function.uncurry f))
    (hg : White (marginal w t) (Function.uncurry g)) (Q : Rotation m) :
    2*((m:ℝ)+1-Fintype.card C) ≤ mixtureError w r t f g Q := by
  have e := sum_le_sum (s := univ) (fun c _ => component_bound hw hr ht hf hg Q c)
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,hw.total] at e
  have step (c : C) := block_energy (hr c) (ht c) (f c) (g c) Q
  simp only [mixtureError,step,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,
    mul_left_comm (w _) 2,← mul_sum,marginal_energy hf,marginal_energy hg]
  linarith

end
end Align
