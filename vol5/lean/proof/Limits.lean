import Infimum

/-! Arbitrarily good sequences are governed by the unpruned oracle.
This also applies when a predictive minimizer does exist. -/
namespace Platonic
noncomputable section
open Approx Align Filter
open scoped Classical Topology
variable {U X A : Type} [Fintype U] [Fintype X] {m : ℕ}

def almostPred (d : Forecast U X A) (p : X → ℝ) (m : ℕ) (b : ℝ) :=
  {f : X → Vec m | White p f ∧ ∃ g, predCost d f g ≤ b}

theorem strict_approx (d : Forecast U X A) (a : Canonical d)
    {p : X → ℝ} (hp : ∀ x, 0 < p x) (e : ∑ x, p x = 1) (k : Fin m)
    {f : X → Vec m} (hf : White p f) {b : ℝ} (c : positiveCost (twins d) f / 2 < b) :
    f ∈ closure (almostPred d p m b) := by
  have h : ∀ᶠ z : X → Vec m in 𝓝 f, positiveCost (twins d) z / 2 < b :=
    (((cost_continuous (twins d)).div_const 2).continuousAt.tendsto).eventually
      (gt_mem_nhds c)
  have g := mem_closure_iff_frequently.mp (compatible_dense d a hp e k hf)
  apply mem_closure_iff_frequently.mpr
  refine (g.and_eventually h).mono ?_
  rintro y ⟨⟨w,u⟩,l⟩
  obtain ⟨v,r⟩ := (compatible_iff _ _).mpr u
  exact ⟨w,v,r.le.trans l.le⟩

theorem approx_closed_upper (d : Forecast U X A) (p : X → ℝ)
    {f : X → Vec m} {b : ℝ} (u : f ∈ closure (almostPred d p m b)) :
    positiveCost (twins d) f / 2 ≤ b := by
  have c : IsClosed {x : X → Vec m | positiveCost (twins d) x / 2 ≤ b} :=
    isClosed_le ((cost_continuous _).div_const _) continuous_const
  refine closure_minimal ?_ c u
  rintro z ⟨_,g,h⟩
  exact (oracle_le d z g).trans h

/-- Among white frames, membership in every closed positive-slack set
is exactly spectral optimality before deleting incompatible directions. -/
theorem limit_iff (d : Forecast U X A) (a : Canonical d) (t : Native X m)
    (h : t.π = twins d) (k : Fin m) {f : X → Vec m} (hf : White t.p f) :
    (∀ δ : ℝ, 0 < δ → f ∈ closure (almostPred d t.p m (positiveCost t.π t.base / 2 + δ)))
      ↔ Optimal t f := by
  constructor
  · intro u
    have l : positiveCost t.π f ≤ positiveCost t.π t.base := by
      by_contra! z
      have y := approx_closed_upper d t.p (u ((positiveCost t.π f -
        positiveCost t.π t.base)/4) (by linarith))
      rw [← h] at y
      linarith
    exact ⟨hf,fun g hg => l.trans ((native_attains t).2 g hg)⟩
  intro w δ dg
  refine strict_approx d a t.pos t.prob k hf ?_
  rw [← h]
  linarith only [w.2 _ t.white,dg]

theorem near_closed_necessity (d : Forecast U X A) (a : Canonical d) (t : Native X m)
    (h : t.π = twins d) (k : Fin m) (C : Set (X → Vec m)) (c : IsClosed C)
    (δ : ℝ) (dg : 0 < δ)
    (fits : almostPred d t.p m (positiveCost t.π t.base / 2 + δ) ⊆ C) :
    ∀ f, Optimal t f → f ∈ C := by
  intro f hf
  exact closure_minimal fits c (((limit_iff d a t h k hf.1).mpr hf) δ dg)

end
end Platonic
