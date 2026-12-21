import Uniform
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace ActiveID
noncomputable section
open Finset
open scoped Classical InnerProductSpace

open PhysicalID
variable {W A Y : Type} [Fintype A] [Nonempty A] [Fintype Y]

def logged (P : W → A → Y → ℝ) (w : W) (r : A × Y) : ℝ :=
  P w r.1 r.2 / Fintype.card A

theorem logged_law (P : W → A → Y → ℝ) (hp : ∀ w a, Law (P w a))
    (w : W) : Law (logged P w) where
  pos r := div_nonneg ((hp w r.1).pos r.2) (Nat.cast_nonneg _)
  total := by
    have hn : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
    simp only [logged,Fintype.sum_prod_type,← sum_div,(hp w _).total]
    simp [hn.ne']

def MenuGap (P : W → A → Y → ℝ) (b : W → Prop) :=
  ∃ d : ℝ, 0 < d ∧ ∀ u v, b u → ¬b v → ∃ a i, 2*d ≤ |P u a i - P v a i|

omit [Fintype Y] in
theorem logged_gap (P : W → A → Y → ℝ) (b : W → Prop) :
    Separated (logged P) b ↔ MenuGap P b := by
  have h : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  constructor
  · rintro ⟨d,hd,f⟩
    refine ⟨d*Fintype.card A,mul_pos hd h,fun u v hu hv => ?_⟩
    obtain ⟨⟨a,y⟩,hxy⟩ := f u v hu hv
    simp only [logged,← sub_div,abs_div,abs_of_pos h,le_div_iff₀ h] at hxy
    exact ⟨a,y,by simpa [mul_assoc] using hxy⟩
  · rintro ⟨d,hd,f⟩
    refine ⟨d/Fintype.card A,div_pos hd h,fun u v hu hv => ?_⟩
    obtain ⟨a,y,hxy⟩ := f u v hu hv
    refine ⟨(a,y),?_⟩
    simp only [logged,← sub_div,abs_div,abs_of_pos h,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hxy h.le

/-- One nonadaptive, uniform, independently randomized logging scheme. -/
theorem reset_iff (P : W → A → Y → ℝ) (hp : ∀ w a, Law (P w a)) (b : W → Prop) :
    (∀ α : ℝ, 0 < α → ∃ n, CanTest (logged P) b n α) ↔ MenuGap P b :=
  (uniform_iff _ (logged_law P hp) b).trans (logged_gap P b)

#print axioms logged_law
#print axioms logged_gap
#print axioms reset_iff

end
end ActiveID
