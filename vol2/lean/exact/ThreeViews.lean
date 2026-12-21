import Path

/-! Even when each site separately agrees perfectly with the other two
taken together, three separate observers may have no nonconstant target. -/
namespace Align
noncomputable section
open Finset Blind
open scoped Matrix
variable {I : Type} [Fintype I] [Nonempty I]

def individual (T : Tri I) : Fin 3 → Event T → I :=
  ![site T,fun s => s.val.2.1,fun s => s.val.2.2]

def Separate (T : Tri I) (m : ℕ) :=
  Joint (V := fun _ : Fin 3 => I) (law T) (individual T) m

theorem graph_count {T : Tri I} (onto : ∀ i, ∃ j k, T i j k ≠ 0)
    (det : ∀ i i' j k, T i j k ≠ 0 → T i' j k ≠ 0 → i = i') (m : ℕ) :
    Split T m ↔ m + 1 ≤ Fintype.card I := by
  obtain ⟨a⟩ := ‹Nonempty I›
  obtain ⟨j,k,e⟩ := onto a
  have : Nonempty (Event T) := ⟨⟨(a,j,k),e⟩⟩
  have b : Blocks (site T) (others T) (site T) := by
    refine ⟨?_,fun _ _ he => he,?_,fun _ t he => ⟨t,he.symm,rfl⟩⟩
    · intro i
      obtain ⟨u,v,h⟩ := onto i
      exact ⟨⟨(i,u,v),h⟩,rfl⟩
    · rintro ⟨⟨i,u⟩,hi⟩ ⟨⟨i',v⟩,hi'⟩ h
      change u = v at h
      subst v
      exact det i i' u.1 u.2 hi hi'
  exact block_count (law_pos T) b m

theorem separate_zero {T : Tri I} (h : ∀ i j, ∃ k, T i j k ≠ 0) (m : ℕ) :
    Separate T m ↔ m = 0 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨k,e⟩ := h i i
  let s₀ : Event T := ⟨(i,i,k),e⟩
  have : Nonempty (Event T) := ⟨s₀⟩
  let c : Event T → Unit := fun _ => ()
  have hc : Function.Surjective c := fun _ => ⟨s₀,rfl⟩
  have cond (w : Event T → Vec m) :
      Realizes (V := fun _ : Fin 3 => I) (individual T) w ↔ Function.FactorsThrough w c := by
    rw [target_iff]
    constructor
    · intro hw s t _
      obtain ⟨r,hr⟩ := h s.val.1 t.val.2.1
      let u : Event T := ⟨(s.val.1,t.val.2.1,r),hr⟩
      exact (hw 0 (a := s) (b := u) rfl).trans (hw 1 (b := t) rfl)
    · exact fun hw _ _ _ _ => hw rfl
  simp only [Separate,Joint,cond]
  rw [through_count (law_pos T) hc]
  simp

variable [DecidableEq I] {L : I → I → I} {U : Matrix I I ℝ}

theorem separated_sites (l : Latin L) (h : Uᵀ * U = 1) (m : ℕ) :
    Separate (cube L U) m ↔ m = 0 := by
  apply separate_zero
  intro i j
  by_contra! hz
  have e : ab (cube L U) i j = 1 := congrArg (fun q : Sq I × Sq I × Sq I => q.1 i j)
    (cube_pairs l h)
  simp [ab,hz] at e

theorem three_splits (l : Latin L) (m : ℕ) :
    let T := cube L 1
    (Split T m ↔ m + 1 ≤ Fintype.card I) ∧
    (Split (second T) m ↔ m + 1 ≤ Fintype.card I) ∧
    (Split (third T) m ↔ m + 1 ≤ Fintype.card I) ∧
    (Separate T m ↔ m = 0) := by
  obtain ⟨z⟩ := ‹Nonempty I›
  refine ⟨clean_split l m,graph_count ?_ ?_ m,graph_count ?_ ?_ m,
    separated_sites l (by simp) m⟩
  · intro j
    exact ⟨L j z,z,(clean_support _ _ _ _).mpr rfl⟩
  · intro j j' i k hj hj'
    exact (l.col k).injective (((clean_support L i j k).mp hj).symm.trans
      ((clean_support L i j' k).mp hj'))
  · intro k
    exact ⟨L z k,z,(clean_support _ _ _ _).mpr rfl⟩
  · intro k k' i j hk hk'
    exact (l.row j).injective (((clean_support L i j k).mp hk).symm.trans
      ((clean_support L i j k').mp hk'))

end
end Align
