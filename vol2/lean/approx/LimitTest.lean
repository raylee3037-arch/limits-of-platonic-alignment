import Pooled
import Mathlib.Tactic.FieldSimp

/-! These quantities are normalized by K*m for a star and K^2*m for the
unordered pair sum. For K at least two, ordinary mean pair MSE differs
from the latter by the bounded factor 2K/(K-1). -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
open Filter Topology
variable {S I : Type} [Fintype S] [Fintype I] {V : I → Type} {p : S → ℝ}
  {v : ∀ i, S → V i} {m : ℕ}

def deficiency (p : S → ℝ) (v : ∀ i, S → V i) (m : ℕ) : ℝ :=
  lossBound p v m / ((Fintype.card I : ℝ) * m)

def starRisk (p : S → ℝ) (v : ∀ i, S → V i) (m : ℕ) :=
  sInf {t : ℝ | StarSumOK p v m (Fintype.card I * m * t)}

def scatterRisk (p : S → ℝ) (v : ∀ i, S → V i) (m : ℕ) :=
  sInf {t : ℝ | Together p v m ((Fintype.card I : ℝ)^2 * m * t)}

theorem inf_bracket {d : ℝ} {s : Set ℝ} (lo : ∀ t ∈ s, d ≤ t) (hi : 2*d ∈ s) :
    d ≤ sInf s ∧ sInf s ≤ 2*d :=
  ⟨le_csInf ⟨_,hi⟩ lo,csInf_le ⟨d,lo⟩ hi⟩

variable [Nonempty I]

theorem star_bracket (hp : ∀ s, 0 < p s) (hd : Fits p v m) (hm : 0 < m) :
    deficiency p v m ≤ starRisk p v m ∧ starRisk p v m ≤ 2 * deficiency p v m := by
  have c : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have c' : (0:ℝ) < (Fintype.card I : ℝ) * m := by positivity
  apply inf_bracket
  · intro t h
    rw [deficiency,div_le_iff₀ c',mul_comm t]
    exact spectral_necessary hp h
  · change StarSumOK p v m (_ * (2 * deficiency p v m))
    rw [deficiency,mul_left_comm,mul_div_cancel₀ _ c'.ne']
    exact spectral_sufficient hp hd

theorem scatter_bracket (hp : ∀ s, 0 < p s) (hd : Fits p v m) (hm : 0 < m) :
    deficiency p v m ≤ scatterRisk p v m ∧ scatterRisk p v m ≤ 2 * deficiency p v m := by
  have c : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have c' : (0:ℝ) < (Fintype.card I : ℝ) * m := by positivity
  apply inf_bracket
  · intro t h
    rw [deficiency,div_le_iff₀ c']
    apply le_of_mul_le_mul_left _ c
    convert pooled_necessary hp h using 1
    ring
  · change Together p v m ((Fintype.card I : ℝ)^2*m * (2 * deficiency p v m))
    convert pooled_sufficient hp hd _ c.le using 1
    rw [deficiency,lossBound]
    have hm' : (0:ℝ) < m := by positivity
    field_simp
    ring

/-- The two-sided comparison in both population tests is enough to obtain
an iff for arbitrary sequences of feasible finite problems. -/
theorem vanishing_iff {d r : ℕ → ℝ} (h : ∀ n, d n ≤ r n ∧ r n ≤ 2*d n) :
    Tendsto r atTop (𝓝 0) ↔ Tendsto d atTop (𝓝 0) := by
  have hd (n : ℕ) : 0 ≤ d n := by linarith only [(h n).1,(h n).2]
  constructor
  · intro hr
    exact tendsto_const_nhds.squeeze hr hd fun n => (h n).1
  · intro he
    have ht : Tendsto (fun i => 2*d i) atTop (𝓝 0) := by
      simpa using he.const_mul 2
    exact tendsto_const_nhds.squeeze ht (fun n => (hd n).trans (h n).1) fun n => (h n).2

end
end Approx
