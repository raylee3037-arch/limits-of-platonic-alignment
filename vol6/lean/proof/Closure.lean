import Horizon
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Measured configurations may have nonclosed achievable graphs.
We work on any compact sublevel closure, not on bounded neural weights. -/
namespace Stable
noncomputable section
open Align Platonic Set
open scoped Classical
variable {X : Type} [TopologicalSpace X]

def ZeroSet (D : Set X) (e : X → ℝ) := closure D ∩ {x | e x = 0}

def Small (D : Set X) (e b : X → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ D, e x < δ → b x < ε

theorem nonnegative_limit {D : Set X} {e : X → ℝ} (ce : Continuous e)
    (nn : ∀ x ∈ D, 0 ≤ e x) : ∀ x ∈ closure D, 0 ≤ e x := by
  exact fun _ h => closure_minimal (t := {x | 0 ≤ e x}) (fun x hx => nn x hx)
    (isClosed_le continuous_const ce) h

theorem zero_nonempty {D : Set X} {e : X → ℝ} (compact : IsCompact (closure D))
    (ce : Continuous e) (nn : ∀ x ∈ D, 0 ≤ e x)
    (low : ∀ δ : ℝ, 0 < δ → ∃ x ∈ D, e x < δ) :
    (ZeroSet D e).Nonempty := by
  obtain ⟨x,hx,_⟩ := low 1 zero_lt_one
  obtain ⟨y,hy,mn⟩ := compact.exists_isMinOn ⟨x,subset_closure hx⟩ ce.continuousOn
  refine ⟨y,hy, le_antisymm ?_ (nonnegative_limit ce nn y hy)⟩
  by_contra! h
  obtain ⟨z,hz,h'⟩ := low _ h
  exact h'.not_ge (mn (subset_closure hz))

theorem small_necessary {D : Set X} {e b : X → ℝ} (ce : Continuous e)
    (cb : Continuous b) (s : Small D e b) : ∀ x ∈ ZeroSet D e, b x ≤ 0 := by
  rintro x ⟨hx,h0⟩
  change e x = 0 at h0
  by_contra! h
  obtain ⟨ε,ep,eh⟩ := exists_between h
  obtain ⟨δ,dp,a⟩ := s ε ep
  have m : closure D ⊆ {z | δ ≤ e z} ∪ {z | b z ≤ ε} := by
    apply closure_minimal _ ((isClosed_le continuous_const ce).union
      (isClosed_le cb continuous_const))
    intro z hz
    rcases le_or_gt δ (e z) with f|f
    · exact Or.inl f
    exact Or.inr (a z hz f).le
  rcases m hx with h'|h'
  · exact (lt_irrefl (0:ℝ)) (dp.trans_le ((show δ ≤ e x from h').trans h0.le))
  exact eh.not_ge h'

theorem small_iff {D : Set X} {e b : X → ℝ} (compact : IsCompact (closure D))
    (ce : Continuous e) (cb : Continuous b) (nn : ∀ x ∈ D, 0 ≤ e x) :
    Small D e b ↔ ∀ x ∈ ZeroSet D e, b x ≤ 0 := by
  refine ⟨small_necessary ce cb,?_⟩
  intro h ε he
  let C := closure D ∩ {x | ε ≤ b x}
  by_cases hn : C.Nonempty
  · have hc : IsCompact C := compact.inter_right (isClosed_le continuous_const cb)
    obtain ⟨x,hx,mn⟩ := hc.exists_isMinOn hn ce.continuousOn
    have pos : 0 < e x := by
      rcases (nonnegative_limit ce nn x hx.1).eq_or_lt with u|u
      · exact False.elim (he.not_ge ((show ε ≤ b x from hx.2).trans (h x ⟨hx.1,u.symm⟩)))
      exact u
    refine ⟨e x,pos,?_⟩
    intro y hy lt
    exact lt_of_not_ge (fun t => lt.not_ge (mn ⟨subset_closure hy,t⟩))
  exact ⟨1,zero_lt_one,fun x hx _ =>
    lt_of_not_ge (fun t => hn ⟨x,subset_closure hx,t⟩)⟩

theorem closed_objective_iff {D : Set X} {e b : X → ℝ} (k : IsCompact D) (d : IsClosed D)
    (ce : Continuous e) (cb : Continuous b) (nn : ∀ x ∈ D, 0 ≤ e x) :
    Small D e b ↔ ∀ x ∈ D, e x = 0 → b x ≤ 0 := by
  rw [small_iff (d.closure_eq.symm ▸ k) ce cb nn,ZeroSet,d.closure_eq]
  exact ⟨fun h x hx h0 => h x ⟨hx,h0⟩,fun h x hx => h x hx.1 hx.2⟩

end
end Stable
