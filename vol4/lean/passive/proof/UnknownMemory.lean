import Orbit
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PhysicalID
noncomputable section
open Finset
open scoped Classical InnerProductSpace

/-! Any choice of one admissible response per environment is a possible world.
For convex response sets and a positive required inner product, existence in
every such world implies existence of a single robust reference function. -/
variable {X E : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [Fintype E]

def Mixtures (G : E → Set X) : Set X :=
  {x | ∃ (w : E → ℝ) (g : E → X), (∀ e, 0 ≤ w e) ∧ ∑ e, w e = 1 ∧
    (∀ e, g e ∈ G e) ∧ ∑ e, w e • g e = x}

theorem merge_response {A : Set X} (hA : Convex ℝ A) {x y : X}
    (hx : x ∈ A) (hy : y ∈ A) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ z ∈ A, (a+b) • z = a • x + b • y := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · have e1 : a = 0 := by linarith
    have e2 : b = 0 := by linarith
    exact ⟨x,hx,by simp [e1,e2]⟩
  · refine ⟨_,hA hx hy (div_nonneg ha h.le) (div_nonneg hb h.le)
      (by rw [← add_div,div_self h.ne']),?_⟩
    rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ h.ne']

theorem mixtures_convex (G : E → Set X) (hc : ∀ e, Convex ℝ (G e)) :
    Convex ℝ (Mixtures G) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨w,g,hw,sw,hg,rfl⟩ := hx
  obtain ⟨v,f,hv,sv,hf,rfl⟩ := hy
  have step := fun e => merge_response (hc e) (hg e) (hf e)
    (mul_nonneg ha (hw e)) (mul_nonneg hb (hv e))
  choose z hz eq using step
  refine ⟨fun e => a*w e + b*v e,z,
    fun e => add_nonneg (mul_nonneg ha (hw e)) (mul_nonneg hb (hv e)),?_,hz,?_⟩
  · rw [sum_add_distrib,← mul_sum,← mul_sum,sw,sv,mul_one,mul_one,hab]
  · rw [Finset.smul_sum,Finset.smul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun e _ => by rw [smul_smul,smul_smul,eq e])

theorem mixtures_hull (G : E → Set X) (hc : ∀ e, Convex ℝ (G e))
    (hne : ∀ e, (G e).Nonempty) : Mixtures G = convexHull ℝ (⋃ e, G e) := by
  apply Set.Subset.antisymm
  · rintro x ⟨w,g,hw,sw,hg,eq⟩
    exact mem_convexHull_of_exists_fintype w g hw sw (fun e => Set.mem_iUnion.mpr ⟨e,hg e⟩) eq
  · apply convexHull_min _ (mixtures_convex G hc)
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    let g := fun e => if e = i then x else (hne e).choose
    refine ⟨fun e => if e = i then 1 else 0,g,fun e => by by_cases he : e = i <;> simp [he],by simp,?_,?_⟩
    · intro e
      by_cases he : e=i
      · subst e
        simpa [g] using hi
      · simpa [g,he] using (hne e).choose_spec
    · rw [Finset.sum_eq_single i]
      · simp [g]
      · intro j _ hji
        simp [hji]
      · simp

theorem uniform_reference_iff [CompleteSpace X] [Nonempty E]
    (G : E → Set X) (hc : ∀ e, Convex ℝ (G e)) (hne : ∀ e, (G e).Nonempty)
    {r : ℝ} (hr : 0 < r) :
    (∀ g : E → X, (∀ e, g e ∈ G e) → ResponseFits (Set.range g) r) ↔
      ResponseFits (⋃ e, G e) r := by
  constructor
  · intro h
    have ne : (⋃ e, G e).Nonempty := by
      obtain ⟨e⟩ := ‹Nonempty E›
      exact (hne e).mono (Set.subset_iUnion G e)
    rw [response_hull_iff ne hr,← mixtures_hull G hc hne]
    rintro x ⟨w,g,hw,sw,hg,eq⟩
    apply (response_hull_iff (Set.range_nonempty g) hr).mp (h g hg)
    exact mem_convexHull_of_exists_fintype w g hw sw (fun e => Set.mem_range_self e) eq
  · rintro ⟨u,hu,ok⟩ g hg
    refine ⟨u,hu,?_⟩
    rintro _ ⟨e,rfl⟩
    exact ok _ (Set.mem_iUnion.mpr ⟨e,hg e⟩)

/-- A simultaneous upper envelope for nonnegative mixtures of Gram entries. -/
theorem mixture_upper {A B : E → E → ℝ} (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (h : ∀ i j, A i j ≤ B i j) :
    ∑ i, ∑ j, w i * w j * A i j ≤ ∑ i, ∑ j, w i * w j * B i j := by
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (hw i) (hw j))

#print axioms merge_response
#print axioms mixtures_convex
#print axioms mixtures_hull
#print axioms uniform_reference_iff
#print axioms mixture_upper
end
end PhysicalID
