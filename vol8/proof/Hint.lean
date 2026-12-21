import GateBound

/-! Exact cost of a candidate hint sent only after a write.
The same analysis applies to each incident neighborhood separately. -/
namespace Relations
noncomputable section
open Finset
open scoped InnerProductSpace
variable {J E : Type} [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def avgRow (u : J → E) := (Fintype.card J:ℝ)⁻¹ • ∑ j,u j
def afterHint (ρ : ℝ) (u : J → E) (j : J) := (1-ρ) • avgRow u+ρ • u j

theorem sum_row (u : J → E) : ∑ j,u j=(Fintype.card J:ℝ) • avgRow u := by
  have hn : (Fintype.card J:ℝ) ≠ 0 := by positivity
  rw [avgRow,smul_smul,mul_inv_cancel₀ hn,one_smul]

theorem sum_hint (ρ : ℝ) (u : J → E) : ∑ j,afterHint ρ u j=∑ j,u j := by
  rw [show (∑ j,afterHint ρ u j)=(∑ _ : J,(1-ρ) • avgRow u)+∑ j,ρ • u j from
    sum_add_distrib,sum_const,card_univ,← smul_sum,sum_row u,← Nat.cast_smul_eq_nsmul ℝ,
    smul_comm (Fintype.card J:ℝ) (1-ρ),← add_smul,sub_add_cancel,one_smul]

theorem hint_zero (u : J → E) : (∀ j,afterHint 0 u j=0) ↔ ∑ j,u j=0 := by
  constructor
  · intro h
    rw [← sum_hint 0 u]
    exact sum_eq_zero fun j _ => h j
  · intro h j
    simp [afterHint,avgRow,h]

theorem hint_full {ρ : ℝ} (hρ : ρ ≠ 0) (u : J → E) :
    (∀ j,afterHint ρ u j=0) ↔ ∀ j,u j=0 := by
  constructor
  · intro h
    have z : ∑ j,u j=0 := by
      rw [← sum_hint ρ u]
      exact sum_eq_zero fun j _ => h j
    intro j
    have t := h j
    simp [afterHint,avgRow,z,hρ] at t
    exact t
  · intro h j
    simp [afterHint,avgRow,h]

theorem hint_energy (ρ : ℝ) (u : J → E) :
    ∑ j, ‖afterHint ρ u j‖^2 =
    (1-ρ^2)*Fintype.card J*‖avgRow u‖^2+ρ^2*∑ j,‖u j‖^2 := by
  have step (j : J) :
      ‖afterHint ρ u j‖^2=(1-ρ)^2*‖avgRow u‖^2+
        (2*(1-ρ)*ρ)*⟪avgRow u,u j⟫_ℝ+ρ^2*‖u j‖^2 := by
    rw [afterHint,norm_add_sq_real,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,
      Real.norm_eq_abs,sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right]
    ring
  have inner_sum_eq : ∑ j,⟪avgRow u,u j⟫_ℝ = Fintype.card J*‖avgRow u‖^2 := by
    rw [← inner_sum,sum_row u,real_inner_smul_right,real_inner_self_eq_norm_sq]
  simp only [step,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,inner_sum_eq]
  ring

end
end Relations
