import Routes
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Which cells may be delivered? A zero signed residual at every
displayed value is equivalent to exact orthogonality to every displayed
test. Comparisons with single-column rotations force these residuals.
-/
namespace Suspension
noncomputable section
open Finset
open scoped Classical
variable {X R S : Type} [Fintype X]

def CellZero (D : X → R) (r : X → ℝ) :=
  ∀ v, (∑ x, if D x=v then r x else 0) = 0

theorem tests_zero [Fintype R] (D : X → R) (r : X → ℝ) :
    CellZero D r ↔ ∀ f : R → ℝ, (∑ x, r x * f (D x)) = 0 := by
  constructor
  · intro h f
    have g : (∑ v, (∑ x, if D x=v then r x else 0) * f v) = 0 := by
      simp only [h _,zero_mul,sum_const_zero]
    simp only [sum_mul,ite_mul,zero_mul] at g
    rw [sum_comm] at g
    simpa using g
  · intro h v
    simpa [mul_ite] using h (fun w => if w=v then 1 else 0)

theorem residual_coarse [Fintype R] [Fintype S] [Nonempty S] {D : X → R}
    {d : X → S} {r : X → ℝ} (e : Supplies D d) (k : CellZero D r) :
    CellZero d r := by
  obtain ⟨g,hg⟩ := (supply_iff D d).mp e
  rw [tests_zero] at k ⊢
  intro f
  simpa only [hg] using k (fun v => f (g v))

/-- Compared to a target direction h, a candidate replacing h with
(t*h+v)/sqrt(1+t^2) changes the score by (2*t*b+d)/(1+t^2), where v
is an orthogonal unit competitor. -/
theorem cross_vanish (b d : ℝ) (opt : ∀ t : ℝ, 2*t*b+d≤0) :
    b=0 ∧ d≤0 := by
  refine ⟨?_,by simpa using opt 0⟩
  by_contra h
  have z := opt ((1-d)/(2*b))
  have e : 2*((1-d)/(2*b))*b=1-d := by field_simp
  linarith

theorem strict_exchange (b d : ℝ) :
    (∀ t : ℝ, 2*t*b+d < 0) ↔ b=0 ∧ d<0 := by
  constructor
  · intro o
    exact ⟨(cross_vanish b d fun t => (o t).le).1,by simpa using o 0⟩
  · rintro ⟨rfl,h⟩ t
    simpa using h

def Allowed (D : X → R) (V : Set (X → ℝ)) (v : X → ℝ) := v ∈ V ∧ Supplies D v

/-- V is the set of orthogonal unit competitors before compression.
Remainders r i are signed masses, so they already include the base law. -/
def Deliver {I : Type} (D : X → R) (H : I → X → ℝ) (r : I → X → ℝ)
    (V : Set (X → ℝ)) (bonus : (X → ℝ) → ℝ) :=
  (∀ i, Supplies D (H i)) ∧ (∀ i, CellZero D (r i)) ∧
    ∀ v, Allowed D V v → bonus v < 0

theorem deliver_coarse [Fintype R] [Fintype S] [Nonempty S] {D : X → R}
    {d : X → S} {I : Type} {H r : I → X → ℝ} {V : Set (X → ℝ)} {c : (X → ℝ) → ℝ}
    (e : Supplies D d) (h : Deliver D H r V c) (keep : ∀ i, Supplies d (H i)) :
    Deliver d H r V c :=
  ⟨keep,fun i => residual_coarse e (h.2.1 i),
    fun v a => h.2.2 v ⟨a.1,fun x y w => a.2 _ _ (e x y w)⟩⟩

/-- Exact single-column tests on all allowed competitors plus the
span condition on the test family. No prescribed semantic target is
needed for the forward implication if one was found by enumeration. -/
theorem face_iff [Fintype R] {D : X → R} {I : Type} [Nonempty I]
    {H r : I → X → ℝ} {V : Set (X → ℝ)} {c : (X → ℝ) → ℝ}
    (keep : ∀ i, Supplies D (H i))
    (spanTest : ∀ i, (∀ v, Allowed D V v → (∑ x, r i x * v x)=0) →
      ∀ f : R → ℝ, (∑ x, r i x * f (D x))=0) :
    Deliver D H r V c ↔
    ∀ i v, Allowed D V v → ∀ t : ℝ, 2*t*(∑ x, r i x * v x)+c v < 0 := by
  constructor
  · intro h i v a
    obtain ⟨f,g⟩ := (supply_iff D v).mp a.2
    have e := (tests_zero D _).mp (h.2.1 i) f
    simp only [g] at e
    exact (strict_exchange _ _).mpr ⟨e,h.2.2 _ a⟩
  · intro h
    exact ⟨keep,fun i => (tests_zero D _).mpr
      (spanTest i fun v a => ((strict_exchange _ _).mp (h i v a)).1),
      fun v a => ((strict_exchange _ _).mp (h (Classical.arbitrary I) v a)).2⟩

end
end Suspension
