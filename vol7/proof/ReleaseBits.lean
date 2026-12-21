import FourierPrice
import Mathlib.Tactic.FieldSimp

/-! Deterministic coordinate release. The encoder publishes the word
with private positions set to false. Only the live public labels count. -/
namespace Suspension
noncomputable section
open Finset
open scoped Classical
variable {d : ℕ}

def localBit (s : Finset (Fin d)) (y : Bits d) (j : Fin d) (x : Bool) : ℝ :=
  if j∈s then 1/2 else if y j=x then 1 else 0
def readBits (s : Finset (Fin d)) (x : Bits d) : Bits d :=
  fun j => if j∈s then false else x j
def cubeLaw (s : Finset (Fin d)) (y x : Bits d) :=
    ∏ j, localBit s y j (x j)
def tagLawBits (s : Finset (Fin d)) (y : Bits d) :=
    cubeLaw sᶜ (flatWord d) y

theorem cube_nn (s : Finset (Fin d)) (y x : Bits d) : 0≤cubeLaw s y x := by
  apply prod_nonneg
  intro j _
  unfold localBit
  split_ifs <;> norm_num

theorem cube_mass (s : Finset (Fin d)) (y : Bits d) : ∑ x, cubeLaw s y x=1 := by
  have h (i) : ∑ x, localBit s y i x=1 := by
    rw [Fintype.sum_bool]
    by_cases t : i ∈ s
    · norm_num [localBit,t]
    cases e : y i <;> simp [localBit,t,e]
  unfold cubeLaw
  rw [← Fintype.prod_sum (localBit s y)]
  simp only [h,prod_const_one]

theorem cube_values (s : Finset (Fin d)) (y x : Bits d) :
    cubeLaw s y x=if ∀ i, i∉s → y i=x i then ((2:ℝ)^s.card)⁻¹ else 0 := by
  have h (j) : localBit s y j (x j)=
      (if j∈s then (2:ℝ)⁻¹ else 1)*(if j∉s → y j=x j then 1 else 0) := by
    simp [localBit]
    split_ifs <;> simp_all
  simp only [cubeLaw,h,prod_mul_distrib,Fintype.prod_boole]
  rw [← prod_filter]
  by_cases t : ∀ i, i∉s → y i=x i
  · rw [ite_eq_left t,ite_eq_left t,mul_one]
    simp
  rw [ite_eq_right t,ite_eq_right t,mul_zero]

theorem cube_count (s : Finset (Fin d)) (y : Bits d) :
    (univ.filter fun x => cubeLaw s y x≠0).card=2^s.card := by
  let a := univ.filter fun x => cubeLaw s y x≠0
  have h (x) (m : x∈a) : cubeLaw s y x=((2:ℝ)^s.card)⁻¹ := by
    have n := (mem_filter.mp m).2
    rw [cube_values] at n ⊢
    split <;> simp_all
  have f : (∑ x ∈ a, cubeLaw s y x)=1 := by
    refine Eq.trans ?_ (cube_mass s y)
    apply sum_subset (subset_univ _)
    intro x _ e
    exact Classical.byContradiction fun t => e (mem_filter.mpr ⟨mem_univ x,t⟩)
  rw [sum_congr (s₂:=a) rfl h,sum_const,nsmul_eq_mul] at f
  have k : (a.card:ℝ)=(2:ℝ)^s.card := by
    rw [←div_eq_mul_inv,div_eq_iff (by positivity),one_mul] at f
    exact f
  exact_mod_cast k

theorem cube_few (s : Finset (Fin d)) (y : Bits d) : Few (cubeLaw s y) (2^s.card) := by
  refine ⟨_,(cube_count s y).le,?_⟩
  intro x h
  simpa using h

theorem tag_count (s : Finset (Fin d)) :
    (univ.filter fun y => tagLawBits s y≠0).card=2^(d-s.card) := by
  unfold tagLawBits
  refine (cube_count sᶜ (flatWord d)).trans ?_
  rw [card_compl,Fintype.card_fin]

theorem release_bayes (s : Finset (Fin d)) (x y : Bits d) :
    tagLawBits s y * cubeLaw s y x =
     if readBits s x=y then ((2:ℝ)^d)⁻¹ else 0 := by
  have e : readBits s x=y ↔ (∀ i, i∉sᶜ → flatWord d i=y i) ∧ (∀ i, i∉s → y i=x i) := by
    constructor
    · rintro rfl
      constructor
      · intro i h
        have t : i∈s := by simpa using h
        simp [readBits,flatWord,t]
      · intro i h
        simp [readBits,h]
    rintro ⟨a,b⟩
    funext i
    by_cases h : i∈s
    · simpa [readBits,h,flatWord] using a i (by simpa)
    simp [readBits,h,b i h]
  rw [tagLawBits,cube_values,cube_values]
  by_cases k : readBits s x=y
  · obtain ⟨l,r⟩ := e.mp k
    have a : s.card≤d := by simpa using card_le_univ s
    rw [ite_eq_left l,ite_eq_left r,ite_eq_left k,← mul_inv,←pow_add,card_compl,
      Fintype.card_fin,Nat.sub_add_cancel a]
  rw [ite_eq_right k]
  split
  next u => rw [ite_eq_right (fun t => k (e.mpr ⟨u,t⟩)),mul_zero]
  next => rw [zero_mul]

theorem hidden_zero {s : Finset (Fin d)} {m : Bits d} {i : Fin d}
    (inside : i∈s) (active : m i=true) (y : Bits d) :
    signal (cubeLaw s y) m=0 := by
  let f (j) (x) := localBit s y j x*signAt (m j) x
  have h : signal (cubeLaw s y) m=∏ j, ∑ x, f j x := by
    rw [Fintype.prod_sum]
    simp only [signal,cubeLaw,contrast,f,prod_mul_distrib]
  rw [h]
  apply prod_eq_zero (mem_univ i)
  norm_num [Fintype.sum_bool,f,localBit,signAt,inside,active]
end
end Suspension
