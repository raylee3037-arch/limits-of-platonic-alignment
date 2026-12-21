import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace PhysicalID
noncomputable section
open Finset
open scoped Classical InnerProductSpace

/-! A common cause can leave several local traces. Connect the values that a
single local decoder is required to identify across physical events. -/
variable {V D : Type} {R : V → V → Prop}

/-- Equality along all co-observation edges is equivalent to equality along
their entire equivalence closure. -/
theorem orbit_constant (f : V → D) :
    (∀ a b, R a b → f a = f b) ↔ ∀ a b, Relation.EqvGen R a b → f a = f b := by
  constructor
  · intro h a b connected
    induction connected with
    | rel a b e => exact h a b e
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  · intro h a b e
    exact h a b (.rel _ _ e)

theorem exact_split (R : V → V → Prop) :
    (∃ f : V → Bool, (∀ x y, R x y → f x = f y) ∧ ∃ a b, f a ≠ f b) ↔
      ∃ a b, ¬ Relation.EqvGen R a b := by
  constructor
  · rintro ⟨f,h,a,b,ne⟩
    exact ⟨a,b,fun e => ne ((orbit_constant f).mp h a b e)⟩
  · rintro ⟨a,b,ne⟩
    let f (v : V) := decide (Relation.EqvGen R a v)
    refine ⟨f, fun x y ex => ?_, a,b,?_⟩
    · have h : Relation.EqvGen R a x ↔ Relation.EqvGen R a y :=
        ⟨fun h => .trans _ _ _ h (.rel _ _ ex), fun h => .trans _ _ _ h (.symm _ _ (.rel _ _ ex))⟩
      simp [f,h]
    · have e : Relation.EqvGen R a a := .refl _
      simp [f,ne,e]

/-- A common physical change of coordinates at all ports cancels when
comparing ports, even if arbitrary changes at each port would not. -/
theorem relative_pose (f g : V → D) (a b : V ≃ V) :
    (∀ x, f (a x) = g (b x)) ↔ ∀ y, f y = g (b (a.symm y)) := by
  constructor
  · intro h y
    simpa using h (a.symm y)
  · intro h x
    simpa using h (a x)

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {I : Type} [Fintype I]

/-- The energy of a multi-port direction is bounded by its target correlations. -/
theorem pooled_loss (F : I → X) (h : X) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hh : ‖h‖ = 1)
    {c : ℝ} (hc : 0 ≤ c) (hf : ∀ i, c ≤ ⟪F i,h⟫_ℝ) :
    1 - ‖∑ i, w i • F i‖^2 ≤ 1-c^2 := by
  have l : c ≤ ⟪∑ i, w i • F i,h⟫_ℝ := by
    rw [sum_inner]
    calc
      c = ∑ i, w i * c := by rw [← sum_mul,hs,one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        rw [real_inner_smul_left]
        exact mul_le_mul_of_nonneg_left (hf i) (hw i)
  have hu := l.trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
  rw [hh,mul_one] at hu
  exact sub_le_sub_left (pow_le_pow_left₀ hc hu 2) _

/-- If every mechanism can be re-oriented independently it may pass, even
though a single orientation across both situations is impossible. -/
theorem orientation_clash {x y : X} (c : ℝ) (hc : 0 < c) :
    ¬ (c ≤ ⟪x,y⟫_ℝ ∧ c ≤ ⟪x,-y⟫_ℝ) := by
  rw [inner_neg_right]
  rintro ⟨a,b⟩
  linarith

#print axioms orbit_constant
#print axioms exact_split
#print axioms relative_pose
#print axioms pooled_loss
#print axioms orientation_clash

end
end PhysicalID
