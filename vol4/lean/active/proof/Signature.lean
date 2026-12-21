import Mathlib.Topology.UrysohnsLemma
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

/-! World classes low/high, attainable acceptance profiles tests,
and a finite-dimensional statistic summary. The physical microcell
construction and estimator in the paper discharge the two premises.
No measurable structure on a controller is being silently postulated. -/
variable {W X : Type} [MetricSpace X]

def Solves (tests : Set (W → ℝ)) (low high : Set W) (α : ℝ) :=
  ∃ f ∈ tests, (∀ u ∈ low, f u ≤ α) ∧ (∀ v ∈ high, 1-α ≤ f v)

def Emulate (tests : Set (W → ℝ)) (σ : W → X) (Z : Set W) :=
  ∀ g : X → ℝ, Continuous g → (∀ x, g x ∈ Set.Icc (0:ℝ) 1) → ∀ η : ℝ, 0 < η →
    ∃ f ∈ tests, ∀ w ∈ Z, |f w-g (σ w)| ≤ η

def Obscure (tests : Set (W → ℝ)) (σ : W → X) (low high : Set W) :=
  ∀ u ∈ low, ∀ v ∈ high, σ u = σ v → ∀ f ∈ tests, ∀ η : ℝ, 0 < η →
    ∃ u' ∈ low, ∃ v' ∈ high, f v' - f u' < η

omit [MetricSpace X] in
theorem signature_necessary {tests : Set (W → ℝ)} {σ : W → X} {low high : Set W}
    (dark : Obscure tests σ low high) {α : ℝ} (ha : α < 1/2)
    (s : Solves tests low high α) : Disjoint (σ '' low) (σ '' high) := by
  obtain ⟨f,hf,hl,hr⟩ := s
  rw [Set.disjoint_left]
  rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,e⟩
  obtain ⟨x,hx,y,hy,k⟩ := dark u hu v hv e.symm f hf (1-2*α) (by linarith)
  linarith [hl x hx,hr y hy]

theorem signature_sufficient {tests : Set (W → ℝ)} {σ : W → X} {low high : Set W}
    (approx : Emulate tests σ (low ∪ high))
    (hl : IsCompact (σ '' low)) (hr : IsCompact (σ '' high))
    (d : Disjoint (σ '' low) (σ '' high)) (α : ℝ) (hα : 0 < α) :
    Solves tests low high α := by
  obtain ⟨g,l,r,k⟩ := exists_continuous_zero_one_of_isClosed hl.isClosed hr.isClosed d
  obtain ⟨f,hf,a⟩ := approx g g.continuous k α hα
  refine ⟨f,hf,fun w hw => ?_,fun w hw => ?_⟩
  · have e : g (σ w) = 0 := l (Set.mem_image_of_mem σ hw)
    have h := (abs_le.mp (a w (Or.inl hw))).2
    linarith
  · have e : g (σ w) = 1 := r (Set.mem_image_of_mem σ hw)
    have h := (abs_le.mp (a w (Or.inr hw))).1
    linarith

theorem signature_iff {tests : Set (W → ℝ)} {σ : W → X} {low high : Set W}
    (approx : Emulate tests σ (low ∪ high))
    (dark : Obscure tests σ low high)
    (hl : IsCompact (σ '' low)) (hr : IsCompact (σ '' high)) :
    (∀ α : ℝ, 0 < α → Solves tests low high α) ↔
      Disjoint (σ '' low) (σ '' high) := by
  exact ⟨fun s => signature_necessary dark (by norm_num) (s (1/3) (by norm_num)),
    signature_sufficient approx hl hr⟩

/-- A coupled experiment with probability of divergence at most d. -/
theorem collision_bound {I : Type} [Fintype I] (p a b d : I → ℝ)
    (h : ∀ i, 0 ≤ p i) (k : ∀ i, a i-b i ≤ d i) :
    ∑ i, p i*a i - ∑ i, p i*b i ≤ ∑ i, p i*d i := by
  rw [← sum_sub_distrib]
  exact sum_le_sum fun i _ => by rw [← mul_sub];exact mul_le_mul_of_nonneg_left (k i) (h i)


/-- A finite coupling certificate for the Obscure premise. Each side uses
actual worlds. A flag dominates the difference of terminal decisions. -/
theorem coupled_pair {I : Type} [Fintype I] {W : Type} (f : W → ℝ)
    (x y : I → W) (p a b d : I → ℝ) (h : ∀ i, 0 ≤ p i)
    (total : ∑ i, p i = 1) (k : ∀ i, a i-b i ≤ d i)
    (ua : ∑ i, p i * a i = ∑ i, p i * f (y i))
    (ub : ∑ i, p i * b i = ∑ i, p i * f (x i))
    {η : ℝ} (c : ∑ i, p i*d i < η) : ∃ i, f (y i)-f (x i) < η := by
  have z := (collision_bound p a b d h k).trans_lt c
  rw [ua,ub,← sum_sub_distrib] at z
  by_contra! l
  have kk : η ≤ ∑ i, (p i*f (y i) - p i*f (x i)) := by
    calc
      _ = ∑ i, p i*η := by rw [← sum_mul,total,one_mul]
      _ ≤ _ := by
        refine sum_le_sum fun i _ => ?_
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left (l i) (h i)
  exact (lt_irrefl _) (kk.trans_lt z)

#print axioms coupled_pair
#print axioms signature_necessary
#print axioms signature_sufficient
#print axioms signature_iff
#print axioms collision_bound

end
end ActiveID
