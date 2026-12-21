import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace ActiveID
noncomputable section
open Finset
open scoped Classical InnerProductSpace

/-- For two promised sides low < high, c is the visible contribution.
A block of mass b can hide any contribution between zero and b. -/
def same_visible (low high b : ℝ) :=
  ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1-b ∧ c ≤ low ∧ high ≤ c+b

theorem common_hole {low high b : ℝ} (h0 : 0 ≤ low)
    (h1 : high ≤ 1) (hb : b ≤ 1) :
    same_visible low high b ↔ high-low ≤ b := by
  constructor
  · rintro ⟨c,_,_,u,v⟩
    linarith
  · intro h
    refine ⟨max 0 (high-b),le_max_left _ _,?_,?_,?_⟩
    · exact max_le (by linarith) (by linarith)
    · exact max_le h0 (by linarith)
    · linarith [le_max_right (0:ℝ) (high-b)]

theorem critical_mass {t γ b : ℝ} (h0 : γ ≤ t) (h1 : t+γ ≤ 1) (hb : b ≤ 1) :
    ¬ same_visible (t-γ) (t+γ) b ↔ b < 2*γ := by
  rw [common_hole (by linarith) h1 hb,not_le]
  constructor <;> intro <;> linarith

/-- Strict control is needed on both estimation and missing mass. -/
theorem visible_cut {s c z low high b err : ℝ}
    (lo : c ≤ s) (hi : s ≤ c+b) (he : |z-c| ≤ err)
    (gap : b+2*err < high-low) :
    (s ≤ low → z < (low+high-b)/2) ∧ (high ≤ s → (low+high-b)/2 < z) := by
  obtain ⟨a,a'⟩ := abs_le.mp he
  constructor <;> intro <;> linarith

/-- Moving a simplex quadratic by a uniform bounded nonnegative
contribution moves its infimum by at most the same amount. -/
theorem bounded_inf {I : Type} [Nonempty I] (u v : I → ℝ)
    (p : ∀ i, 0 ≤ u i) (b : ℝ) (h : ∀ i, u i ≤ v i ∧ v i ≤ u i+b) :
    iInf u ≤ iInf v ∧ iInf v ≤ iInf u+b := by
  have pu : BddBelow (Set.range u) := ⟨0,by rintro _ ⟨i,rfl⟩;exact p i⟩
  have pv : BddBelow (Set.range v) := ⟨0,by rintro _ ⟨i,rfl⟩;exact (p i).trans (h i).1⟩
  constructor
  · exact le_ciInf fun i => (ciInf_le pu i).trans (h i).1
  · apply sub_le_iff_le_add.mp
    exact le_ciInf fun i => sub_le_iff_le_add.mpr ((ciInf_le pv i).trans (h i).2)

variable {I : Type} [Fintype I]
def form (G : I → I → ℝ) (x : I → ℝ) : ℝ := ∑ i, ∑ j, x i * x j * G i j
def positiveCone (G : I → I → ℝ) :=
  ∀ x : I → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ form G x

theorem scale_all (G : I → I → ℝ) (a : I → ℝ) (ha : ∀ i, 0 < a i) :
    positiveCone (fun i j => a i * a j * G i j) ↔ positiveCone G := by
  constructor
  · intro h x hx
    have hh := h (fun i => x i/a i) (fun i => div_nonneg (hx i) (ha i).le)
    convert hh using 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hi := (ha i).ne'
    have hj := (ha j).ne'
    field_simp
  · intro h x hx
    convert h (fun i => a i*x i) (fun i => mul_nonneg (ha i).le (hx i)) using 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring

theorem matrix_sandwich (L G U : I → I → ℝ)
    (h : ∀ i j, L i j ≤ G i j ∧ G i j ≤ U i j) :
    (positiveCone L → positiveCone G) ∧ (¬ positiveCone U → ¬ positiveCone G) := by
  constructor
  · intro f x hx
    exact (f x hx).trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (h i j).1 (mul_nonneg (hx i) (hx j)))
  · intro f g
    apply f
    intro x hx
    exact (g x hx).trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (h i j).2 (mul_nonneg (hx i) (hx j)))

theorem form_stable (G F : I → I → ℝ) (δ : ℝ)
    (h : ∀ i j, |G i j-F i j| ≤ δ) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (e : ∑ i, x i = 1) :
    |form G x - form F x| ≤ δ := by
  simp only [form,← sum_sub_distrib,← mul_sub]
  calc
    _ ≤ ∑ i, ∑ j, x i * x j * δ := by
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul,abs_of_nonneg (mul_nonneg (hx i) (hx j))]
      exact mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (hx i) (hx j))
    _ = _ := by simp only [← sum_mul,← mul_sum,e,mul_one,one_mul]

#print axioms common_hole
#print axioms critical_mass
#print axioms visible_cut
#print axioms bounded_inf
#print axioms scale_all
#print axioms matrix_sandwich
#print axioms form_stable

end
end ActiveID
