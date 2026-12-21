import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! A prompt, a triple and one shared distance table. The selector sees
the prompt but not the triple. Distinct triples have disjoint stimuli. -/
namespace Relations
open Finset Function
open scoped Classical
variable {X C S : Type}

def points3 (d i : Fin 3) : ℤ :=
  if i=d then 5 else (i.val:ℤ)

def separation3 (f : Fin 3 → ℤ) (d : Fin 3) : ℤ :=
  (f (d+1)-f (d+2))^2

def ranks3 (f : Fin 3 → ℤ) (d : Fin 3) : Prop :=
  ∀ j, j≠d → separation3 f d<separation3 f j

theorem draw3 (d : Fin 3) : ranks3 (points3 d) d := by
  intro j
  fin_cases d <;> fin_cases j <;> decide

theorem unique3 {f : Fin 3 → ℤ} {d e : Fin 3} (hd : ranks3 f d) (he : ranks3 f e) :
    d=e := by
  by_contra z
  exact (hd e (Ne.symm z)).not_ge (he d z).le

def properNames (seen : X → C → Prop) (a : X → C → Fin 3) (s : C → S) :=
  ∀ x i j, seen x i → seen x j → s i=s j → a x i=a x j

theorem tables_iff (seen : X → C → Prop) (a : X → C → Fin 3) (s : C → S) :
    (∃ f : S → X → Fin 3 → ℤ, ∀ x i, seen x i → ranks3 (f (s i) x) (a x i))
    ↔ properNames seen a s := by
  constructor
  · rintro ⟨f,h⟩ x i j hi hj he
    have z := h x i hi
    rw [he] at z
    exact unique3 z (h x j hj)
  · intro h
    let req (x : X) (t : S) (i : C) := seen x i ∧ s i=t
    let val (x : X) (t : S) :=
      if e : ∃ i, req x t i then a x e.choose else 0
    refine ⟨fun t x => points3 (val x t),fun x i hi => ?_⟩
    have e : ∃ j, req x (s i) j := ⟨i,hi,rfl⟩
    have eq : val x (s i)=a x i := by
      rw [show val x (s i)=a x e.choose by simp [val,e]]
      exact h x _ _ e.choose_spec.1 hi e.choose_spec.2
    change ranks3 (points3 (val x (s i))) _
    rw [eq]
    exact draw3 _

theorem name_clique [Fintype S] (seen : X → C → Prop) (a : X → C → Fin 3)
    (s : C → S) (h : properNames seen a s) (T : Finset C)
    (cl : ∀ i∈T,∀ j∈T,i≠j → ∃ x, seen x i ∧ seen x j ∧ a x i≠a x j) :
    T.card ≤ Fintype.card S := by
  have inj : Set.InjOn s T := by
    intro i hi j hj same
    by_contra ne
    obtain ⟨x,oi,oj,bad⟩ := cl i hi j hj ne
    exact bad (h x i j oi oj same)
  rw [← card_image_of_injOn inj]
  exact card_le_univ _

variable [Fintype X]
noncomputable def misses {A : Type} (f g : X → A) := (univ.filter (fun x => f x≠g x)).card

theorem ordinal_lower {A : Type} (f g w : X → A) :
    misses f g ≤ 2 * max (misses f w) (misses g w) := by
  have sub : univ.filter (fun x => f x≠g x) ⊆
      univ.filter (fun x => f x≠w x) ∪ univ.filter (fun x => g x≠w x) := by
    intro x hx
    simp only [mem_filter,mem_univ,true_and] at hx
    simp only [mem_union,mem_filter,mem_univ,true_and]
    by_cases h : f x=w x
    · exact Or.inr fun e => hx (h.trans e.symm)
    · exact Or.inl h
  have bound : misses f g ≤ misses f w+misses g w :=
    (card_le_card sub).trans (card_union_le _ _)
  rw [two_mul]
  exact bound.trans (Nat.add_le_add (le_max_left _ _) (le_max_right _ _))

end Relations
