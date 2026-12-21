import Rigid
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Orthogonal agreement of independently selected optima on *all* events.
The index S can carry time, path and environment. No common training measure. -/
namespace Platonic
noncomputable section
open Align Function
open scoped InnerProductSpace Classical
variable {I S Z : Type} {m : ℕ}

def gram (f : S → Vec m) (s t : S) := ⟪f s, f t⟫_ℝ

def Rotates (f g : S → Vec m) := ∃ R : Rotation m, ∀ s, f s = R (g s)

def Pairs (V : I → Set (S → Vec m)) :=
  ∀ i j, i ≠ j → ∀ f ∈ V i, ∀ g ∈ V j, Rotates f g

def OneTarget (V : I → Set (S → Vec m)) :=
  ∃ h : S → Vec m, ∀ i, ∀ f ∈ V i, Rotates f h

def OneGram (V : I → Set (S → Vec m)) :=
  ∃ K : S → S → ℝ, ∀ i, ∀ f ∈ V i, gram f = K

def AllTuples (V : I → Set (S → Vec m)) :=
  ∀ g : I → S → Vec m, (∀ i, g i ∈ V i) → ∃ h : S → Vec m, ∀ i, Rotates (g i) h

theorem rotated_gram {f g : S → Vec m} (h : Rotates f g) : gram f = gram g := by
  obtain ⟨R,r⟩ := h
  funext s t
  simp only [gram,r,R.inner_map_map]

/-- Finite linear combinations suffice even for an unlimited horizon. -/
theorem gram_rotation {f g : S → Vec m} (h : gram f = gram g) : Rotates f g := by
  have he (s t : S) : ⟪f s,f t⟫_ℝ = ⟪g s,g t⟫_ℝ := congrFun (congrFun h s) t
  have hn (a : S →₀ ℝ) :
      ‖Finsupp.linearCombination ℝ f a‖ = ‖Finsupp.linearCombination ℝ g a‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
      real_inner_smul_left,real_inner_smul_right,he]
  obtain ⟨Q,hQ⟩ := match_maps _ _ hn
  refine ⟨Q,fun s => ?_⟩
  simpa only [Finsupp.linearCombination_single,one_smul] using hQ (Finsupp.single s 1)

variable {V : I → Set (S → Vec m)}

/- Independent choices in at least two populations also compare two
different solutions of the *same* modality via a fixed other solution. -/
theorem pairs_kernel [Nontrivial I] (feas : ∀ i, (V i).Nonempty)
    (ok : Pairs V) : OneGram V := by
  obtain ⟨i,j,ne⟩ := exists_pair_ne I
  obtain ⟨f,hf⟩ := feas i
  obtain ⟨g,hg⟩ := feas j
  refine ⟨gram f,?_⟩
  intro a x hx
  by_cases e : a = i
  · subst a
    exact (rotated_gram (ok i j ne x hx g hg)).trans (rotated_gram (ok i j ne f hf g hg)).symm
  exact rotated_gram (ok a i e x hx f hf)

theorem common_iff [Nonempty I] (feas : ∀ i, (V i).Nonempty) :
    OneTarget V ↔ OneGram V := by
  constructor
  · rintro ⟨h,ok⟩
    exact ⟨gram h,fun i f hf => rotated_gram (ok i f hf)⟩
  rintro ⟨K,k⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨f,hf⟩ := feas i
  exact ⟨f,fun j g hg => gram_rotation ((k j g hg).trans (k i f hf).symm)⟩

theorem tuples_pairs (feas : ∀ i, (V i).Nonempty)
    (ok : AllTuples V) : Pairs V := by
  choose a ha using feas
  intro i j hij x hx y hy
  let r := fun k => if k=i then x else if k=j then y else a k
  have hr : ∀ k, r k ∈ V k := by
    intro k
    dsimp [r]
    split
    · subst k;exact hx
    split
    · subst k;exact hy
    exact ha k
  obtain ⟨h,t⟩ := ok r hr
  apply gram_rotation
  have b := (rotated_gram (t i)).trans (rotated_gram (t j)).symm
  simpa [r,hij.symm] using b

/-- A target allowed to depend on the tuple is equivalent, for exact
agreement, to one fixed target serving all possible solutions. -/
theorem independent_iff [Nontrivial I] (feas : ∀ i, (V i).Nonempty) :
    AllTuples V ↔ OneGram V := by
  refine ⟨fun h => pairs_kernel feas (tuples_pairs feas h),?_⟩
  intro h
  obtain ⟨g,t⟩ := (common_iff feas).mpr h
  exact fun a ha => ⟨g,fun i => t i (a i) (ha i)⟩

theorem pair_iff [Nontrivial I] (feas : ∀ i, (V i).Nonempty) :
    Pairs V ↔ OneGram V := by
  exact ⟨pairs_kernel feas,fun h => tuples_pairs feas ((independent_iff feas).mpr h)⟩

/-- Requiring a function of the *named* state is stronger. It suffices
to impose the fibre condition on one actual optimum. -/
theorem semantic_iff [Nonempty I] (feas : ∀ i, (V i).Nonempty) (z : S → Z) :
    (∃ h : Z → Vec m, ∀ i, ∀ f ∈ V i, Rotates f (h ∘ z)) ↔
    OneGram V ∧ ∃ i, ∃ f ∈ V i, FactorsThrough f z := by
  constructor
  · rintro ⟨h,u⟩
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨f,hf⟩ := feas i
    refine ⟨(common_iff feas).mp ⟨h ∘ z,u⟩,i,f,hf,?_⟩
    obtain ⟨Q,e⟩ := u i f hf
    intro a b hab
    rw [e,e,comp_apply,comp_apply,hab]
  rintro ⟨⟨K,k⟩,i,f,hf,t⟩
  let h := extend z f (fun _ => 0)
  have hh : h ∘ z = f := funext fun s => t.extend_apply (fun _ => 0) s
  refine ⟨h,?_⟩
  rw [hh]
  exact fun j g hg => gram_rotation ((k j g hg).trans (k i f hf).symm)

theorem unseen {f g : S → Vec m} {s : S}
    (h : ‖f s‖ ≠ ‖g s‖) : ¬ Rotates f g := by
  rintro ⟨R,p⟩
  exact h (by rw [p,R.norm_map])

end
end Platonic
