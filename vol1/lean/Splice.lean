import Gate
import OneInterval

/-! The gate's sector-level value is supplied by the explicit OneGate
interface of project 001. The finite equality of profiles is unconditional. -/
namespace Blind
noncomputable section
open Rise
variable {I J : Type} [Fintype I] [Fintype J] {s : ℝ}

def net (G : OneGate s) (on : Bool) := if on then oneJump G else 0

theorem normalized (hs : Narrow s) (G : OneGate s) :
    31/64 * unitK s < oneJump G ∧ oneJump G < 1/2 * unitK s := by
  obtain ⟨l,u⟩ := half_gap hs G
  have he := small_square hs
  have hk := (unit_bounds hs.1).1
  exact ⟨(lt_div_iff₀ hk).mp (by linarith), (div_lt_iff₀ hk).mp (by linarith)⟩

theorem gate_separation (P : Placement) (F : Matrix I J ℝ) (hs : Narrow s) (G : OneGate s) :
    profile P F true = profile P F false ∧ net G false = 0 ∧
    31/64 * unitK s < net G true ∧ net G true < 1/2 * unitK s :=
  ⟨profiles P F,rfl,normalized hs G⟩

theorem price_error (hs : Narrow s) (G : OneGate s) (x : ℝ) :
    31/128 * unitK s < max |x - net G false| |x - net G true| := by
  simp only [net,Bool.false_eq_true,ite_false,ite_true,sub_zero]
  have lo := (normalized hs G).1
  have h₁ := (le_abs_self x).trans (le_max_left |x| |x - oneJump G|)
  have h₂ := (neg_le_abs (x - oneJump G)).trans (le_max_right |x| |x - oneJump G|)
  linarith

theorem gate_estimator (P : Placement) (F : Matrix I J ℝ) (hs : Narrow s)
    (G : OneGate s)
    (predict : ((Plane →ₗ[ℝ] ℝ) → ℝ → ℕ × Polynomial ℝ) → ℝ) :
    31/128 * unitK s < max |predict (profile P F false) - net G false|
      |predict (profile P F true) - net G true| := by
  rw [profiles P F]
  exact price_error hs G _

end
end Blind
