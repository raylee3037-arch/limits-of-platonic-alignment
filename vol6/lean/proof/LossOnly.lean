import Probes

/-! From optimal value curves alone to the original uniform quantifiers. -/
namespace Stable
noncomputable section
open Align Platonic Set
open scoped Classical
variable {I S : Type} [Fintype S] {m : ℕ}

def SameSlopes (A : I → Study S m) :=
  ∃ a : ℝ, 0 < a ∧ (∀ i, slopeAtZero (query (A i) reserve) a) ∧
  ∃ K : S → S → ℝ, ∀ s t i, slopeAtZero (query (A i) (component s t)) (K s t)

theorem slopes_necessary [Fintype I] [Nontrivial I] (A : I → Study S m)
    (h : Independent A) : SameSlopes A := by
  obtain ⟨δ,p,bound,⟨K,hK⟩⟩ := (architecture_iff A).mp h
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  have ex : (zeroOutput (A i) δ).Nonempty := copies_nonempty (restrict (A i) δ p (bound i))
  obtain ⟨F,hF⟩ := ex
  have r : ∀ j, ∀ G ∈ zeroOutput (A j) δ, reserve G = reserve F :=
    fun j G hg => common_power ((hK j G hg).trans (hK i F hF).symm)
  refine ⟨reserve F,reserve_pos F,?_,fun s t => K s t * reserve F,?_⟩
  · intro j
    rw [query_iff _ reserve_unit,read_limits _ reserve_cont _ p (bound j)]
    exact r j
  intro s t j
  rw [query_iff _ (component_unit _ _),read_limits _ (component_cont _ _) _ p (bound j)]
  intro G hg
  rw [component,r j G hg,hK j G hg]

theorem slopes_sufficient [Fintype I] [Nontrivial I] (A : I → Study S m)
    (h : SameSlopes A) : Independent A := by
  obtain ⟨a,pos,rad,K,hK⟩ := h
  have r : ∀ i, reads (A i) reserve a := fun i =>
    (query_iff _ reserve_unit _).mp (rad i)
  choose d p b using fun i => recover_bounded (A i) pos (r i)
  obtain ⟨j,_,low⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  have k : ∀ i, boundedAt (A i) (d j) := by
    intro i
    obtain ⟨R,u⟩ := b i
    refine ⟨R,?_⟩
    rintro F ⟨w,⟨mW,l⟩,eq⟩
    exact u F ⟨w,⟨mW,lt_of_lt_of_le (show w.1 < d j from l) (low i (Finset.mem_univ _))⟩,eq⟩
  apply (architecture_iff A).mpr
  refine ⟨d j,p j,k,fun s t => K s t / a,?_⟩
  intro i F hf
  have ra := (read_limits _ reserve_cont _ (p j) (k i)).mp (r i) F hf
  funext s t
  have h1 := (query_iff _ (component_unit s t) _).mp (hK s t i)
  have h2 := (read_limits _ (component_cont s t) _ (p j) (k i)).mp h1 F hf
  rw [component,ra] at h2
  exact (eq_div_iff pos.ne').mpr h2

theorem loss_only_iff [Fintype I] [Nontrivial I] (A : I → Study S m) :
    Independent A ↔ SameSlopes A :=
  ⟨slopes_necessary A,slopes_sufficient A⟩

end
end Stable
