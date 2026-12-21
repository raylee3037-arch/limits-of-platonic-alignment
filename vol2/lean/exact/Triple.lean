import Worlds
import Margins

/-! From a signed coefficient tensor to its positive coordinate events.
The Born-type square is taken in the displayed basis only. -/
namespace Align
noncomputable section
open Finset Blind
variable {I : Type}

abbrev Event (T : Tri I) := {s : I × I × I // T s.1 s.2.1 s.2.2 ≠ 0}

def sqMass (T : Tri I) (s : Event T) : ℝ := (T s.val.1 s.val.2.1 s.val.2.2)^2

def site (T : Tri I) (s : Event T) := s.val.1
def others (T : Tri I) (s : Event T) := s.val.2
def leftView (T : Tri I) (s : Event T) := (s.val.1,s.val.2.1)
def rightView (T : Tri I) (s : Event T) := (s.val.1,s.val.2.2)

variable [Fintype I]

def law (T : Tri I) (s : Event T) : ℝ := sqMass T s / ∑ t, sqMass T t

theorem total_pos (T : Tri I) [Nonempty (Event T)] : 0 < ∑ t, sqMass T t :=
  sum_pos (fun s _ => sq_pos_of_ne_zero s.property) univ_nonempty

theorem law_pos (T : Tri I) (s : Event T) : 0 < law T s := by
  have : Nonempty (Event T) := ⟨s⟩
  exact div_pos (sq_pos_of_ne_zero s.property) (total_pos T)

theorem law_one (T : Tri I) [Nonempty (Event T)] : ∑ s, law T s = 1 := by
  simp only [law, ← sum_div, div_self (total_pos T).ne']

/-- No raw coordinate is present in both views. -/
def Split (T : Tri I) (m : ℕ) := Possible (law T) (site T) (others T) m

/-- Both views contain the first coordinate. -/
def Context (T : Tri I) (m : ℕ) := Possible (law T) (leftView T) (rightView T) m

theorem full_split [Nonempty I] {T : Tri I} (h : ∀ i j k, T i j k ≠ 0) (m : ℕ) :
    Split T m ↔ m = 0 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let s₀ : Event T := ⟨(i,i,i),h i i i⟩
  have : Nonempty (Event T) := ⟨s₀⟩
  have hc : Blocks (site T) (others T) (fun _ => ()) :=
    ⟨fun _ => ⟨s₀,rfl⟩, fun _ _ _ => rfl, fun _ _ _ => rfl,
      fun s t _ => ⟨⟨(s.val.1,t.val.2),h _ _ _⟩,rfl,rfl⟩⟩
  rw [Split,block_count (law_pos T) hc]
  simp

theorem full_context [Nonempty I] {T : Tri I} (h : ∀ i j k, T i j k ≠ 0) (m : ℕ) :
    Context T m ↔ m + 1 ≤ Fintype.card I := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have : Nonempty (Event T) := ⟨⟨(i,i,i),h i i i⟩⟩
  have hc : Blocks (leftView T) (rightView T) (site T) := by
    refine ⟨fun a => ⟨⟨(a,i,i),h _ _ _⟩,rfl⟩,fun _ _ e => congrArg (fun p : I × I => p.1) e,
      fun _ _ e => congrArg (fun p : I × I => p.1) e,fun s t e => ?_⟩
    exact ⟨⟨(s.val.1,s.val.2.1,t.val.2.2),h _ _ _⟩, rfl,Prod.ext e rfl⟩
  exact block_count (law_pos T) hc m

end
end Align
