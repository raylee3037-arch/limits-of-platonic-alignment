import Exposure
import Mathlib.Data.Fintype.EquivFin
/-! A leaf of the active experiment. The key type is a disjoint union
of I (still possible settings) and X (other keys). The release must not
change the posterior on any one of I. Its private slot is needed to
separate all the possible keys in the public cell. -/
namespace Suspension
noncomputable section
open Finset
open scoped Classical
variable {I X R : Type} [Fintype I] [Fintype X] [Fintype R]

def marked (w : I ⊕ X → R → ℝ) (r : R) :=
  univ.filter fun i => 0 < w (Sum.inl i) r
def ordinary (w : I ⊕ X → R → ℝ) (r : R) :=
  univ.filter fun x => 0 < w (Sum.inr x) r
def cellMass (w : I ⊕ X → R → ℝ) (r : R) :=
  (∑ i, w (Sum.inl i) r) + ∑ x, w (Sum.inr x) r

structure ValidLeaf (w : I ⊕ X → R → ℝ) (b : ℕ) : Prop where
  nn : ∀ x r, 0≤w x r
  total : ∀ x, ∑ r, w x r=1
  cap : ∀ r, (marked w r).card + (ordinary w r).card ≤ b

def NeutralLeaf (w : I ⊕ X → R → ℝ) :=
  ∀ i r, ((Fintype.card I:ℝ)+Fintype.card X)*w (Sum.inl i) r=cellMass w r

variable {w : I ⊕ X → R → ℝ} {b : ℕ}

theorem cell_active (v : ValidLeaf w b) (r : R) :
    0<cellMass w r ↔ ∃ x, 0<w x r := by
  constructor
  · intro h
    by_contra! q
    have z (u) := le_antisymm (q u) (v.nn u r)
    simp [cellMass,z] at h
  rintro ⟨x,h⟩
  have left : 0 ≤ ∑ i, w (Sum.inl i) r := sum_nonneg fun _ _ => v.nn _ _
  have right : 0 ≤ ∑ x, w (Sum.inr x) r := sum_nonneg fun _ _ => v.nn _ _
  cases x with
  | inl i => exact add_pos_of_pos_of_nonneg (lt_of_lt_of_le h
      (single_le_sum (s:=univ) (f:=fun j => w (Sum.inl j) r) (fun _ _ => v.nn _ _)
        (mem_univ i))) right
  | inr x => exact add_pos_of_nonneg_of_pos left (lt_of_lt_of_le h
      (single_le_sum (s:=univ) (f:=fun j => w (Sum.inr j) r) (fun _ _ => v.nn _ _)
        (mem_univ x)))

omit [Fintype R] in
theorem every_setting (q : NeutralLeaf w) {r : R} (h : 0<cellMass w r) :
    marked w r=univ := by
  ext i
  simp only [marked,mem_filter,mem_univ,true_and,iff_true]
  by_contra! z
  exact h.not_ge ((q i r) ▸ mul_nonpos_of_nonneg_of_nonpos (by positivity) z)

theorem choose_live (v : ValidLeaf w b) (x : I ⊕ X) :
    ∃ r, 0<w x r := by
  by_contra! h
  have a := sum_nonpos (s:=univ) fun r _ => h r
  linarith [v.total x]

theorem leaf_necessary (v : ValidLeaf w b) (q : NeutralLeaf w) :
    Fintype.card X ≤ Fintype.card R * (b-Fintype.card I) := by
  choose y hy using fun x : X => choose_live v (Sum.inr x)
  have u (r : R) :
      (univ.filter fun x => y x=r).card ≤ b-Fintype.card I := by
    have s : (univ.filter fun x => y x=r) ⊆ ordinary w r := by
      intro x m
      obtain ⟨_,e⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨mem_univ _,by rw [←e]; exact hy x⟩
    apply le_trans (card_le_card s)
    by_cases h : 0<cellMass w r
    · have a := v.cap r
      rw [every_setting q h,card_univ] at a
      omega
    have a : ordinary w r=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun x t => h ((cell_active v r).mpr ⟨_,(mem_filter.mp t).2⟩)
    simp [a]
  have a := sum_le_sum (s:=univ) fun r _ => u r
  have c : (∑ r, (univ.filter fun x => y x=r).card)=Fintype.card X := by
    simp only [card_filter]
    rw [sum_comm]
    simp
  simpa [c] using a

def loadCount (e : X ↪ R × Fin b) (r : R) :=
    ∑ x, if (e x).1=r then (1:ℝ) else 0
def splitLeaf (I : Type) (e : X ↪ R × Fin b) : I ⊕ X → R → ℝ
  | .inl _,r => loadCount e r / Fintype.card X
  | .inr x,r => if (e x).1=r then 1 else 0

omit [Fintype R] in
theorem split_neutral [Nonempty X] (I : Type) [Fintype I] (e : X ↪ R × Fin b) :
    NeutralLeaf (splitLeaf I e) := by
  have h : (Fintype.card X:ℝ)≠0 := by positivity
  intro i r
  simp only [cellMass,splitLeaf,sum_const,card_univ,nsmul_eq_mul]
  change _ = _ + loadCount e r
  rw [add_mul,mul_div_cancel₀ _ h]

omit [Fintype R] in
theorem ordinary_cap (I : Type) (e : X ↪ R × Fin b) (r : R) :
    (ordinary (splitLeaf I e) r).card ≤ b := by
  let M := ordinary (splitLeaf I e) r
  have same (x : M) : (e x.val).1=r := by
    have a := (mem_filter.mp x.property).2
    by_contra h
    simp [splitLeaf,h] at a
  have inj : Function.Injective (fun x : M => (e x.val).2) := by
    intro x y h
    exact Subtype.ext (e.injective (Prod.ext ((same x).trans (same y).symm) h))
  simpa [M] using Fintype.card_le_of_injective _ inj

theorem split_valid [Nonempty X] (e : X ↪ R × Fin b) (I : Type) [Fintype I] :
    ValidLeaf (splitLeaf I e) (Fintype.card I+b) := by
  constructor
  · rintro (i|x) r
    · have nn : 0≤loadCount e r := sum_nonneg fun _ _ => by split <;> norm_num
      exact div_nonneg nn (by positivity)
    simp only [splitLeaf]
    split <;> norm_num
  · rintro (i|x)
    · simp only [splitLeaf,loadCount,div_eq_mul_inv,←sum_mul]
      rw [sum_comm]
      simp [Fintype.card_ne_zero]
    simp [splitLeaf]
  · exact fun r => Nat.add_le_add (card_le_univ _) (ordinary_cap I e r)

theorem leaf_iff [Nonempty X] :
    (∃ w : I ⊕ X → R → ℝ, ValidLeaf w b ∧ NeutralLeaf w) ↔
    Fintype.card X ≤ Fintype.card R*(b-Fintype.card I) := by
  refine ⟨fun ⟨_,v,q⟩ => leaf_necessary v q,fun h => ?_⟩
  have t : Fintype.card I≤b := by
    by_contra! bad
    rw [Nat.sub_eq_zero_of_le bad.le,mul_zero] at h
    exact (Fintype.card_pos (α:=X)).not_ge h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α:=X) (β:=R × Fin (b-Fintype.card I)) (by simpa using h)
  exact ⟨_,by simpa [Nat.add_sub_of_le t] using split_valid e I,split_neutral I e⟩

theorem leaf_needs_draws [Nonempty I] (v : ValidLeaf w b) (q : NeutralLeaf w)
    (fixed : ∀ x r s, 0<w x r → 0<w x s → r=s) :
    Fintype.card I + Fintype.card X ≤ b := by
  let i := Classical.arbitrary I
  obtain ⟨r,h⟩ := choose_live v (Sum.inl i)
  have m := every_setting q ((cell_active v r).mpr ⟨_,h⟩)
  have a : ordinary w r=univ := by
    ext x
    obtain ⟨s,hs⟩ := choose_live v (Sum.inr x)
    have c := every_setting q ((cell_active v s).mpr ⟨_,hs⟩)
    have e := fixed _ r s h ((mem_filter.mp (c.symm ▸ mem_univ i : i ∈ marked w s)).2)
    simp [ordinary,e,hs]
  simpa [m,a] using v.cap r
end
end Suspension
