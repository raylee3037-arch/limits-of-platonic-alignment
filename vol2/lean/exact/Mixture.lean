import Energy

/-! Whitened agreement limits how few product components could have generated
the observations. The component index is even allowed to be accessible to both
encoders. No linearity of the encoders is assumed. -/
namespace Align
noncomputable section
open Finset
open scoped InnerProductSpace
variable {C J K : Type} [Fintype C] [Fintype J] [Fintype K] {m : ℕ}

structure Weights {I : Type} [Fintype I] (p : I → ℝ) : Prop where
  pos : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

def marginal (w : C → ℝ) (r : C → J → ℝ) (a : C × J) := w a.1 * r a.1 a.2

def mean (r : J → ℝ) (f : J → Vec m) := ∑ j, r j • f j

theorem marginal_one {w : C → ℝ} {r : C → J → ℝ} (hw : Weights w)
    (hr : ∀ c, Weights (r c)) : ∑ a, marginal w r a = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [marginal,← mul_sum,fun c => (hr c).total,mul_one,hw.total]

theorem unit_projection {p : J → ℝ} {f : J → Vec m}
    (hf : White p f) (u : Vec m) :
    (∑ j, p j * ⟪f j,u⟫_ℝ^2) = ‖u‖^2 := by
  rw [← real_inner_self_eq_norm_sq,inner_coords]
  simp only [inner_coords,sq,Fintype.sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  have e (b : Fin m) :
      (∑ j, p j * (f j a * u a * (f j b * u b))) =
        (if a = b then 1 else 0) * (u a * u b) := by
    rw [← hf.2 a b,sum_mul]
    apply sum_congr rfl
    intro j _
    ring
  simp [e,ite_mul]

theorem shifted_projection {p : J → ℝ} {f : J → Vec m} (hp : ∑ j, p j = 1)
    (hf : White p f) (u : Vec m) :
    (∑ j, p j * (⟪f j,u⟫_ℝ + 1)^2) = ‖u‖^2 + 1 := by
  simp only [add_sq,mul_one,one_pow,mul_add,sum_add_distrib,
    mul_left_comm (p _) 2,← mul_sum,centered_inner hf,unit_projection hf,hp]
  ring

theorem mean_square {p : J → ℝ} (hp : Weights p) (u : J → ℝ) :
    (∑ j, p j * u j)^2 ≤ ∑ j, p j * (u j)^2 := by
  let a := ∑ j, p j * u j
  have e (j : J) : p j * (u j-a)^2 = p j * u j^2 - 2*a * (p j * u j) + a^2 * p j := by ring
  have h : 0 ≤ ∑ j, p j * (u j-a)^2 :=
    sum_nonneg fun j _ => mul_nonneg (hp.pos j) (sq_nonneg _)
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,hp.total] at h
  dsimp [a] at h
  linarith

theorem mean_limit {w : C → ℝ} {r : C → J → ℝ} (hw : Weights w)
    (hr : ∀ c, Weights (r c)) {f : C → J → Vec m}
    (hf : White (marginal w r) (Function.uncurry f)) (c : C) :
    w c * ‖mean (r c) (f c)‖^2 ≤ 1 - w c := by
  let u := mean (r c) (f c)
  let val (a : C) (j : J) := ⟪f a j,u⟫_ℝ + 1
  have total : (∑ a, w a * ∑ j, r a j * val a j ^ 2) = ‖u‖^2+1 := by
    rw [← shifted_projection (marginal_one hw hr) hf u,Fintype.sum_prod_type]
    simp only [marginal,Function.uncurry,val,mul_sum,mul_assoc]
  have av : (∑ j, r c j * val c j) = ‖u‖^2+1 := by
    have e : (∑ j, r c j * ⟪f c j,u⟫_ℝ) = ⟪u,u⟫_ℝ := by
      conv_rhs => lhs; unfold u mean
      rw [sum_inner]
      simp only [real_inner_smul_left]
    simp only [val,mul_add,mul_one,sum_add_distrib,(hr c).total,e,real_inner_self_eq_norm_sq]
  have h : w c * (‖u‖^2+1)^2 ≤ ‖u‖^2+1 := by
    calc
      _ ≤ w c * ∑ j, r c j * val c j^2 := by
        rw [← av]
        exact mul_le_mul_of_nonneg_left (mean_square (hr c) _) (hw.pos c)
      _ ≤ ∑ a, w a * ∑ j, r a j * val a j ^ 2 :=
        single_le_sum (f := fun a => w a * ∑ j, r a j * val a j ^ 2)
          (fun a _ => mul_nonneg (hw.pos a) (sum_nonneg fun j _ =>
            mul_nonneg ((hr a).pos j) (sq_nonneg _))) (mem_univ c)
      _ = _ := total
  have h' : w c * (‖u‖^2+1) ≤ 1 := by
    apply le_of_mul_le_mul_right _ (show 0 < ‖u‖^2 + 1 by positivity)
    rw [one_mul,mul_assoc,← sq]
    exact h
  change w c * ‖u‖^2 ≤ 1 - w c
  linarith

end
end Align
