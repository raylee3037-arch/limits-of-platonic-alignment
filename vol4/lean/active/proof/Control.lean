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

/-! A state includes the original deployment mechanism and any current
apparatus memory. The action kernel is a relation of possible outcomes.
Enabledness is checked at every possible state. -/
variable {A O X : Type}

inductive Tree (A O : Type) where
  | stop : Bool → Tree A O
  | act : A → (O → Tree A O) → Tree A O

variable (step : X → A → O → X → Prop) (price : A → ℕ) (b : X → Bool)

def enabled (step : X → A → O → X → Prop) (x : X) (a : A) :=
  ∃ y z, step x a y z

def posterior (step : X → A → O → X → Prop) (U : Set X) (a : A) (y : O) : Set X :=
  {z | ∃ x ∈ U, step x a y z}

def succeeds : ℕ → ℕ → Tree A O → X → Prop
  | _, _, .stop d, x => b x = d
  | 0, _, .act _ _, _ => False
  | n+1, c, .act a f, x =>
    price a ≤ c ∧ enabled step x a ∧
    ∀ y z, step x a y z → succeeds n (c-price a) (f y) z

def winning : ℕ → ℕ → Set X → Prop
  | 0, _, U => ∃ d, ∀ x ∈ U, b x = d
  | n+1, c, U => (∃ d, ∀ x ∈ U, b x = d) ∨
    ∃ a, price a ≤ c ∧ (∀ x ∈ U, enabled step x a) ∧
       ∀ y, winning n (c-price a) (posterior step U a y)

theorem tree_iff (n c : ℕ) (U : Set X) :
    winning step price b n c U ↔ ∃ t, ∀ x ∈ U, succeeds step price b n c t x := by
  induction n generalizing c U with
  | zero =>
    constructor
    · rintro ⟨d,h⟩
      exact ⟨.stop d,fun x hx => by simpa [succeeds] using h x hx⟩
    · rintro ⟨t,h⟩
      rw [winning]
      cases t with
      | stop d => exact ⟨d,fun x hx => by simpa [succeeds] using h x hx⟩
      | act a f => exact ⟨false,fun x hx => False.elim (by simpa [succeeds] using h x hx)⟩
  | succ n ih =>
    rw [winning]
    constructor
    · rintro (⟨d,h⟩|⟨a,p,ena,f⟩)
      · exact ⟨.stop d,fun x hx => by simpa [succeeds] using h x hx⟩
      · choose t ht using fun y => (ih _ _).mp (f y)
        refine ⟨.act a t,fun x hx => ?_⟩
        rw [succeeds]
        exact ⟨p,ena x hx,fun y z hz => ht y z ⟨x,hx,hz⟩⟩
    · rintro ⟨t,h⟩
      cases t with
      | stop d => exact Or.inl ⟨d,fun x hx => by simpa [succeeds] using h x hx⟩
      | act a f =>
        by_cases hne : U.Nonempty
        · simp only [succeeds] at h
          obtain ⟨x,hx⟩ := hne
          refine Or.inr ⟨a,(h x hx).1,fun y hy => (h y hy).2.1,fun y => (ih _ _).mpr ⟨f y,?_⟩⟩
          rintro z ⟨u,hu,huz⟩
          exact (h u hu).2.2 y z huz
        · exact Or.inl ⟨false,fun x hx => False.elim (hne ⟨x,hx⟩)⟩

theorem subset_win {U V : Set X} (sub : V ⊆ U) {n c : ℕ}
    (w : winning step price b n c U) : winning step price b n c V := by
  obtain ⟨t,h⟩ := (tree_iff step price b _ _ _).mp w
  exact (tree_iff step price b _ _ _).mpr ⟨t,fun x hx => h x (sub hx)⟩

/-- A persistent opposite pair defeats every finite adaptive experiment.
The negative result does not need any assumption on action cost. -/
theorem persistent_pair (R : X → X → Prop)
    (opp : ∀ u v, R u v → b u ≠ b v)
    (persist : ∀ u v, R u v → ∀ a, enabled step u a → enabled step v a →
      ∃ y z w, step u a y z ∧ step v a y w ∧ R z w)
    (n c : ℕ) {U : Set X} {u v : X} (hu : u ∈ U) (hv : v ∈ U) (r : R u v) :
    ¬winning step price b n c U := by
  induction n generalizing c U u v with
  | zero =>
    rw [winning]
    rintro ⟨d,h⟩
    exact opp u v r ((h u hu).trans (h v hv).symm)
  | succ n ih =>
    rw [winning]
    rintro (⟨d,h⟩|⟨a,_,ena,h⟩)
    · exact opp u v r ((h u hu).trans (h v hv).symm)
    · obtain ⟨y,z,w,hz,hw,r'⟩ := persist u v r a (ena u hu) (ena v hv)
      exact ih _ (U:=posterior step U a y) ⟨u,hu,hz⟩ ⟨v,hv,hw⟩ r' (h y)

theorem goal_readable (U : Set X) (t : X → O) :
    (∃ g : O → Bool, ∀ x ∈ U, g (t x) = b x) ↔
      ∀ u ∈ U, ∀ v ∈ U, t u = t v → b u = b v := by
  constructor
  · rintro ⟨g,h⟩ u hu v hv e
    rw [← h u hu,← h v hv,e]
  · intro h
    let g := fun y => decide (∃ u ∈ U, t u = y ∧ b u = true)
    refine ⟨g,fun x hx => ?_⟩
    have k : (∃ u ∈ U, t u = t x ∧ b u = true) ↔ b x = true := by
      constructor
      · rintro ⟨u,hu,e,l⟩
        exact (h u hu x hx e).symm.trans l
      · exact fun z => ⟨x,hx,rfl,z⟩
    simp [g,k]

#print axioms tree_iff
#print axioms subset_win
#print axioms persistent_pair
#print axioms goal_readable

end
end ActiveID
