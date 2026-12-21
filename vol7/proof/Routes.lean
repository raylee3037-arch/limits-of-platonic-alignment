import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset

/-! Causal records. The input at a node contains only the wires arriving
there. A family of candidate paths must use the same local rule across paths. -/
namespace Suspension
open Function Finset
open scoped Classical
noncomputable section
variable {Ω X Y D A B U V I : Type}

def Supplies (x : Ω → X) (y : Ω → Y) : Prop := ∀ a b, x a = x b → y a = y b

theorem supply_iff [Nonempty Y] (x : Ω → X) (y : Ω → Y) :
    Supplies x y ↔ ∃ f : X → Y, ∀ w, f (x w) = y w := by
  constructor
  · intro h
    let f := fun z : X => if e : ∃ w, x w = z then y e.choose else Classical.arbitrary Y
    refine ⟨f,fun w => ?_⟩
    have e : ∃ a, x a = x w := ⟨w,rfl⟩
    simp only [f,dite_eq_left e]
    exact h _ w e.choose_spec
  · rintro ⟨f,h⟩ a b e
    rw [← h a,← h b,e]

theorem simultaneous_rules {In Out : I → Type} [∀ i, Nonempty (Out i)]
    (x : ∀ i, Ω → In i) (y : ∀ i, Ω → Out i) :
    (∀ i, Supplies (x i) (y i)) ↔ ∃ f : ∀ i, In i → Out i, ∀ i w, f i (x i w) = y i w := by
  constructor
  · intro h
    have h' := fun i => (supply_iff (x i) (y i)).mp (h i)
    choose f hf using h'
    exact ⟨f,hf⟩
  · rintro ⟨f,h⟩ i
    exact (supply_iff _ _).mpr ⟨f i,h i⟩

theorem supply_pair (x : Ω → X) (y : Ω → Y) (z : Ω → D) :
    Supplies x (fun w => (y w,z w)) ↔ Supplies x y ∧ Supplies x z := by
  constructor
  · intro h
    exact ⟨fun a b e => congrArg Prod.fst (h a b e),fun a b e => congrArg Prod.snd (h a b e)⟩
  rintro ⟨h,g⟩ a b e
  exact Prod.ext (h a b e) (g a b e)

/-- A state need distinguish exactly the rows of continuation answers.
The suffix set is the same at every reachable prefix. -/
theorem continuation_iff [Nonempty D] (answer : X → Y → D) (code : X → A) :
    (∃ next : A → Y → D, ∀ x y, next (code x) y = answer x y) ↔
    Supplies code answer := by
  rw [supply_iff]
  exact ⟨fun ⟨next,h⟩ => ⟨next,fun x => funext (h x)⟩,
    fun ⟨next,h⟩ => ⟨next,fun x y => congrFun (h x) y⟩⟩

/-- A stochastic encoder is described by the nonempty supports of its
messages, so the impossibility applies to randomized rules as well. -/
structure ExactRoute (answer : X → Y → D) (A B : Type) where
  live : X → A × B → Prop
  total : ∀ x, ∃ z, live x z
  decode : A × B → Y → D
  correct : ∀ x z, live x z → ∀ y, decode z y = answer x y

variable {answer : X → Y → D}

theorem must_separate (r : ExactRoute answer A B) (diff : Injective answer)
    {x y : X} {m : A × B} (a : r.live x m) (b : r.live y m) : x=y :=
  diff (funext fun t => (r.correct x m a t).symm.trans (r.correct y m b t))

theorem route_capacity [Fintype X] [Fintype A] [Fintype B]
    (r : ExactRoute answer A B) (diff : Injective answer) :
    Fintype.card X ≤ Fintype.card A * Fintype.card B := by
  choose f hf using r.total
  have j : Injective f := by
    intro x y e
    have u : r.live x (f y) := e ▸ hf x
    exact must_separate r diff u (hf y)
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective f j

/-- Given the exposed cell, at most card B possible values of any
specified function of the prefix can remain. -/
theorem posterior_support [Fintype U] [Fintype B]
    (r : ExactRoute answer A B) (diff : Injective answer) (digit : X → U) (a : A) :
    (univ.filter fun u => ∃ x b, digit x = u ∧ r.live x (a,b)).card ≤ Fintype.card B := by
  let T := univ.filter fun u => ∃ x b, digit x = u ∧ r.live x (a,b)
  have t : ∀ u : T, ∃ x b, digit x = u.val ∧ r.live x (a,b) :=
    fun u => (mem_filter.mp u.property).2
  choose x b h using t
  have j : Injective b := by
    intro u v e
    have a1 := (h u).2
    rw [e] at a1
    have a2 := must_separate r diff a1 (h v).2
    exact Subtype.ext ((h u).1.symm.trans ((congrArg digit a2).trans (h v).1))
  have c := Fintype.card_le_of_injective b j
  rwa [Fintype.card_coe] at c

/-- In the independent-column world the product support is conditional
on the common payload. A single blank for all payloads makes any common
deterministic output constant. -/
theorem common_factor [Nonempty A] [Nonempty B] (f : X → A → D) (g : X → B → D)
    (eq : ∀ x a b, f x a = g x b) :
    ∃ h : X → D, (∀ x a, f x a = h x) ∧ ∀ x b, g x b = h x := by
  let a := Classical.arbitrary A
  let b := Classical.arbitrary B
  exact ⟨fun x => f x a,fun x u => (eq x u b).trans (eq x a b).symm,
    fun x v => (eq x a v).symm⟩

theorem blank_forces_constant (f : X → A → D) (g : X → B → D)
    (eq : ∀ x a b, f x a = g x b) (a : A) (erase : ∀ x y, f x a = f y a) :
    ∀ x y u v, f x u = g y v := by
  intro x y u v
  exact (eq x u v).trans ((eq x a v).symm.trans ((erase x y).trans (eq y a v)))

end
end Suspension
