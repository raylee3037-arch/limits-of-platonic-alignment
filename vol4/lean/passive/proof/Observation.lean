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

/-! Partial identification with physical histories. All calibration access is
part of the observation maps. A hidden state is not a free decoder input. -/
variable {W F T I X D : Type}

def hasSolution (works : W → F → Prop) (w : W) := ∃ f, works w f

/-- A decision after one specific record with a nonempty compatibility set. -/
theorem record_iff (live : W → Prop) (yes : W → Prop) :
    (∃ b : Prop, ∀ w, live w → (yes w ↔ b)) ↔
    ¬ ∃ u v, live u ∧ live v ∧ yes u ∧ ¬ yes v := by
  constructor
  · rintro ⟨b,h⟩ ⟨u,v,hu,hv,a,c⟩
    exact c ((h v hv).mpr ((h u hu).mp a))
  · intro no
    refine ⟨∃ u, live u ∧ yes u, fun v hv => ⟨fun a => ⟨v,hv,a⟩, ?_⟩⟩
    rintro ⟨u,hu,a⟩
    by_contra c
    exact no ⟨u,v,hu,hv,a,c⟩

theorem physical_factor_iff (view : W → T) (f : W → D) [Nonempty D] :
    (∃ g : T → D, ∀ w, f w = g (view w)) ↔
    ∀ u v, view u = view v → f u = f v := by
  constructor
  · rintro ⟨g,h⟩ u v eq
    rw [h u, h v, eq]
  · intro h
    let g (t : T) := if ex : ∃ u, view u = t then f (Classical.choose ex)
      else Classical.choice (inferInstance : Nonempty D)
    refine ⟨g, fun w => ?_⟩
    have hw : ∃ u, view u = view w := ⟨w,rfl⟩
    unfold g
    split
    · next h' => exact h w (Classical.choose h') (Classical.choose_spec h').symm
    · next h' => exact (h' hw).elim

/-- Every two mechanisms of opposite labels must be separated by a retained test. -/
theorem calibration_iff (R : W → I → T) (keep : Set I) (yes : W → Prop) :
    (∃ d : (keep → T) → Prop, ∀ w, yes w = d (fun i => R w i.val)) ↔
    ∀ u v, yes u → ¬ yes v → ∃ i ∈ keep, R u i ≠ R v i := by
  rw [physical_factor_iff (fun w (i : keep) => R w i.val) yes]
  constructor
  · intro h u v hu hv
    by_contra! he
    exact hv ((h u v (funext fun i => he i.val i.property)) ▸ hu)
  · intro h u v eq
    apply propext
    constructor
    · intro hu
      by_contra hv
      obtain ⟨i,hi,hn⟩ := h u v hu hv
      exact hn (congrFun eq ⟨i,hi⟩)
    · intro hv
      by_contra hu
      obtain ⟨i,hi,hn⟩ := h v u hv hu
      exact hn (congrFun eq.symm ⟨i,hi⟩)

/-- A physical decoder must work on the entire fiber, including hidden device states. -/
theorem one_recipe_iff (view : W → T) (works : W → F → Prop) [Nonempty F] :
    (∃ choose : T → F, ∀ w, works w (choose (view w))) ↔
    ∀ t, ∃ f, ∀ w, view w = t → works w f := by
  constructor
  · rintro ⟨g,hg⟩ t
    exact ⟨g t, fun w hw => by rw [← hw]; exact hg w⟩
  · intro h
    exact ⟨fun t => (h t).choose, fun w => (h (view w)).choose_spec w rfl⟩

/-- Testing that a formula exists does not provide an implementable formula. -/
theorem recipe_gap :
    (∀ w : Bool, hasSolution (fun u f : Bool => u = f) w) ∧
    ¬ (∃ g : Unit → Bool, ∀ w : Bool, w = g ()) := by
  refine ⟨fun w => ⟨w,rfl⟩, ?_⟩
  rintro ⟨g,h⟩
  exact Bool.false_ne_true ((h false).trans (h true).symm)

def passive (x : ℝ × ℝ) : ℝ := x.1 - x.2
def reversed (x : ℝ × ℝ) : ℝ := x.1 + x.2

theorem passive_ambiguity :
    ¬ ∃ f : ℝ → ℝ, ∀ x : ℝ × ℝ, f (passive x) = x.1 := by
  rintro ⟨f,h⟩
  have h1 := h (1,1)
  have h2 := h (-1,-1)
  norm_num [passive] at h1 h2
  linarith

theorem extra_shift (d : ℝ) :
    ¬ ∃ f : ℝ × ℝ → ℝ, ∀ x : ℝ × ℝ, f (passive x, passive x - d) = x.1 := by
  rintro ⟨f,h⟩
  exact passive_ambiguity ⟨fun t => f (t,t-d),h⟩

theorem reverse_recovers (x : ℝ × ℝ) :
    ((passive x + reversed x)/2, (reversed x - passive x)/2) = x := by
  apply Prod.ext <;> simp only [passive, reversed] <;> ring

theorem second_port_recovers (x : ℝ × ℝ) :
    (x.1, x.1 - passive x) = x := by
  simp [passive]

/-- If the second exposure has an unconstrained offset the ambiguity returns. -/
theorem hidden_drift :
    ¬ ∃ f : ℝ × ℝ → ℝ, ∀ (x : ℝ × ℝ) (d : ℝ),
      f (passive x, reversed x + d) = x.1 := by
  rintro ⟨f,h⟩
  have h1 := h (1,1) (-2)
  have h2 := h (-1,-1) 2
  norm_num [passive, reversed] at h1 h2
  linarith

/-- On a binary full-support grid, common information of a passive port and
a direct reference is constant although together they identify the full state. -/
theorem passive_common_constant {f g : ℝ → ℝ}
    (h : ∀ b a : ℝ, (b=1 ∨ b= -1) → (a=1 ∨ a= -1) → f (b-a) = g b) :
    g 1 = g (-1) := by
  have p := h 1 1 (.inl rfl) (.inl rfl)
  have n := h (-1) (-1) (.inr rfl) (.inr rfl)
  rw [sub_self] at p n
  exact p.symm.trans n

#print axioms record_iff
#print axioms physical_factor_iff
#print axioms calibration_iff
#print axioms one_recipe_iff
#print axioms recipe_gap
#print axioms passive_ambiguity
#print axioms extra_shift
#print axioms reverse_recovers
#print axioms second_port_recovers
#print axioms hidden_drift
#print axioms passive_common_constant

end
end PhysicalID
