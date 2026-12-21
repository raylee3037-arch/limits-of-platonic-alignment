import Balanced

/-! The spectral step after orthogonal decomposition of a whitened
frame. The leading score bounds the reward per displaced column.
In particular, an attained tie refutes the universal statement. -/
namespace Suspension
noncomputable section
open Finset

variable {F : Type}

def Wins (score : F → ℝ) (f : F) := ∀ g, score g ≤ score f

def Forces (score loss : F → ℝ) := ∀ f, Wins score f → loss f = 0

structure SplitBound (score loss : F → ℝ) (m a d : ℝ) : Prop where
  existsBest : ∃ f, Wins score f
  base : ∃ f, score f = m*a
  nonneg : ∀ f, 0 ≤ loss f
  upper : ∀ f, score f ≤ (m-loss f)*a+loss f*d
  rotateOne : ∃ g, 0 < loss g ∧ (m-1)*a+d ≤ score g

theorem exact_gap {score loss : F → ℝ} {m a d : ℝ} (h : SplitBound score loss m a d) :
    Forces score loss ↔ d<a := by
  constructor
  · intro ok
    obtain ⟨f,hf⟩ := h.existsBest
    have t := h.upper f
    rw [ok f hf] at t
    obtain ⟨g,lg,hg⟩ := h.rotateOne
    by_contra! z
    have w : Wins score g := fun u => (hf u).trans (by linarith)
    exact lg.ne' (ok g w)
  · intro gap f hf
    obtain ⟨g,e⟩ := h.base
    apply le_antisymm _ (h.nonneg _)
    by_contra! t
    nlinarith [h.upper f,hf g,mul_pos t (sub_pos.mpr gap)]

theorem near_gap {score loss : F → ℝ} {m a d : ℝ} (h : SplitBound score loss m a d)
    (f : F) (e : ℝ) (near : ∀ g, score g ≤ score f + e) :
    (a-d) * loss f ≤ e := by
  obtain ⟨g,c⟩ := h.base
  linarith [h.upper f,near g]

theorem squared_gap {score loss : F → ℝ} {m a d : ℝ} (h : SplitBound score loss m (a^2) (d^2))
    (x : 0<a) (y : 0≤d) : Forces score loss ↔ d<a := by
  rw [exact_gap h]
  constructor
  · intro e
    by_contra! l
    exact (not_le.mpr e) (pow_le_pow_left₀ x.le l 2)
  · intro e
    nlinarith [mul_pos (sub_pos.mpr e) (show 0<a+d by linarith)]

variable {R U : Type} [Fintype R] [Fintype U]

def TopExposure (μ : R → ℝ) (p : R → U → ℝ) (z : ℝ) :=
  Below μ p z ∧ ∀ x, Below μ p x → z≤x

theorem safe_iff_force {score loss : F → ℝ} {m ρ s z : ℝ}
    {μ : R → ℝ} {p : R → U → ℝ} (hs : 0<s) (k : TopExposure μ p z)
    (b : SplitBound score loss m ρ (s*z)) :
    SafeScore μ p s ρ ↔ Forces score loss := by
  rw [exact_gap b]
  exact ⟨fun ⟨a,e,t⟩ => lt_of_le_of_lt (mul_le_mul_of_nonneg_left (k.2 a e) hs.le) t,
    fun t => ⟨z,k.1,t⟩⟩

theorem balanced_top {μ : R → ℝ} {p : R → U → ℝ} {z c : ℝ}
    (hn : 1 < (Fintype.card U:ℝ)) (b : Balanced μ p z c) :
    TopExposure μ p z := by
  refine ⟨fun f e => (isotropic_energy b f e).le,?_⟩
  intro x h
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (by exact_mod_cast
    (show 0 < (Fintype.card U:ℝ) by linarith))
  have t := h (spike u) (spike_centered u)
  rw [isotropic_energy b _ (spike_centered u),spike_norm] at t
  exact le_of_mul_le_mul_right t (mul_pos (by linarith) (by linarith))

/-- From a balanced moment array to all maximizers, with both action
separation and the private price in the forward direction below. -/
theorem balanced_all {score loss : F → ℝ} {m ρ s z c : ℝ}
    {μ : R → ℝ} {p : R → U → ℝ} {b : ℕ}
    (hn : 1 < (Fintype.card U:ℝ)) (hb : 0<b) (hs : 0<s)
    (hμ : ∀ r, 0 ≤ μ r) (mass : ∑ r, μ r = 1)
    (rows : ∀ r, ∑ u, p r u=1) (k : ∀ r, Few (p r) b)
    (mom : Balanced μ p z c)
    (eq : (Fintype.card U:ℝ)=b*(1+((Fintype.card U:ℝ)-1)*z))
    (bound : SplitBound score loss m ρ (s*z)) :
    Forces score loss ↔ s*(Fintype.card U:ℝ) < b*(s+((Fintype.card U:ℝ)-1)*ρ) :=
  (safe_iff_force hs (balanced_top hn mom) bound).symm.trans
    (balanced_safe_iff hn hb hs hμ mass rows k mom eq)

theorem physical_lower {score loss : F → ℝ} {m ρ s z : ℝ}
    {G A B : Type} [AddGroup G] [Fintype G] [Fintype A] [Fintype B]
    {L : ℕ} {δ : G} (hl : 1 < L) (step : δ ≠ 0) (hb : 0 < Fintype.card B) (hs : 0<s)
    (route : ExactRoute (readPort δ (L:=L)) A B)
    (μ : R → ℝ) (p : R → Fin L → ℝ) (shown : R → A)
    (hμ : ∀ r, 0 ≤ μ r) (mass : ∑ r, μ r = 1) (rows : ∀ r, ∑ u, p r u=1)
    (h : ∀ r u, p r u ≠ 0 → ∃ (x : G × Fin L) (b : B), x.2 = u ∧ route.live x (shown r,b))
    (k : TopExposure μ p z) (bound : SplitBound score loss m ρ (s*z))
    (pass : Forces score loss) :
    Fintype.card G * L ≤ Fintype.card A * Fintype.card B ∧
    s*L < (Fintype.card B:ℝ)*(s+((L:ℝ)-1)*ρ) :=
  carry_bill hl step hb hs route μ p shown hμ mass rows h ((safe_iff_force hs k bound).mpr pass)

end
end Suspension
