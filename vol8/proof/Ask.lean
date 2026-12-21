import Rigid
import Mathlib.Tactic.Linarith

/-! A binary request can be omitted exactly on a subset carrying the
same Gram table. Outside it, even a randomized signal must separate
the requests if both answers must be exact. -/
namespace Relations
noncomputable section
open Finset Align
open scoped Classical InnerProductSpace
variable {X E L : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {u v : X → E}

def Compatible (u v : X → E) (s : Finset X) :=
  ∀ i ∈ s, ∀ j ∈ s, ⟪u i,u j⟫_ℝ=⟪v i,v j⟫_ℝ

def Resolve (u v : X → E) (s : Finset X) :=
  ∃ (Q : E ≃ₗᵢ[ℝ] E) (f : X → Bool → E),
    ∀ i, f i true=u i ∧ f i (decide (i ∈ s))=Q (v i)

theorem omit_exactly (u v : X → E) (s : Finset X) :
    Resolve u v s ↔ Compatible u v s := by
  constructor
  · rintro ⟨Q,f,h⟩ i hi j hj
    have p (t) (ht : t∈s) : u t=Q (v t) := by
      have z := (h t).2
      rw [decide_eq_true ht] at z
      exact (h t).1.symm.trans z
    rw [p i hi,p j hj,Q.inner_map_map]
  · intro h
    obtain ⟨Q,q⟩ := (rotation_iff_gram (fun i : s => u i.val) (fun i : s => v i.val)).mpr
      (fun i j => h i.val i.property j.val j.property)
    refine ⟨Q,fun i b => if b then u i else Q (v i),fun i => ⟨rfl,?_⟩⟩
    by_cases e : i∈s
    · simpa only [e,decide_true,↓reduceIte] using q ⟨i,e⟩
    · simp [e]

omit [FiniteDimensional ℝ E] in
theorem ambiguous_pairs (Q : E ≃ₗᵢ[ℝ] E) (f : X → L → E)
    (possible : X → Bool → L → Prop)
    (h : ∀ x l, possible x true l → f x l=u x)
    (g : ∀ x l, possible x false l → f x l=Q (v x))
    {s : Finset X} (overlap : ∀ x∈s, ∃ l, possible x true l ∧ possible x false l) :
    Compatible u v s := by
  have a (x) (hx : x∈s) : u x=Q (v x) := by
    obtain ⟨l,r,t⟩ := overlap x hx
    exact (h x l r).symm.trans (g x l t)
  intro i hi j hj
  rw [a i hi,a j hj,Q.inner_map_map]

variable [Fintype X]
theorem exact_ask_budget (u v : X → E) (p : X → ℝ) (b : ℝ) (one : ∑ i,p i=1) :
    (∃ s : Finset X, Resolve u v s ∧ ∑ i ∈ sᶜ, p i ≤ b) ↔
    ∃ s : Finset X, Compatible u v s ∧ 1-b ≤ ∑ i∈s,p i := by
  apply exists_congr
  intro s
  rw [omit_exactly]
  have a := (sum_add_sum_compl s p).trans one
  exact and_congr_right fun _ => by constructor <;> intro h <;> linarith

end
end Relations
