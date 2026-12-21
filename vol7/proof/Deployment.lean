import Population
import Routes

/-! Join a causal model supplied as possible event paths to the native
population laws of 010. The choice of a feasible design precedes the
independent choice of trained outputs. -/
namespace Suspension
noncomputable section
open Platonic Align Approx
open scoped Classical

variable {P Ω I N G : Type} {m : ℕ}
variable {In Out : N → Type} [∀ n, Nonempty (Out n)]
variable {X : P → I → Type} [∀ p i, Fintype (X p i)]
variable (ok : P → Prop) (obs : P → ∀ n, Ω → In n) (msg : P → ∀ n, Ω → Out n)

def Local (p : P) : Prop :=
  ∃ f : ∀ n, In n → Out n, ∀ n w, f n (obs p n w) = msg p n w

theorem active_exact [Nontrivial I]
    (d : ∀ p i, Native (X p i) m) (c : ∀ p i, Clean (d p i))
    (v : ∀ p i, Ω → X p i) :
    (∃ p, ok p ∧ Local obs msg p ∧ AllTuples (trained (d p) (v p))) ↔
    ∃ p, ok p ∧ (∀ n, Supplies (obs p n) (msg p n)) ∧
      (∀ i, Invisible (d p i) (v p i)) ∧ ∃ K, ∀ i, baseK (d p) (v p) i = K := by
  apply exists_congr
  intro p
  rw [Local,← simultaneous_rules,population_exact (d p) (c p) (v p)]

theorem active_exact_full [Nontrivial I]
    (d : ∀ p i, Native (X p i) m) (c : ∀ p i, Clean (d p i))
    (v : ∀ p i, Ω → X p i) (hv : ∀ p i, Function.Surjective (v p i)) :
    (∃ p, ok p ∧ Local obs msg p ∧ AllTuples (trained (d p) (v p))) ↔
    ∃ p, ok p ∧ (∀ n, Supplies (obs p n) (msg p n)) ∧
      (∀ i j, ¬ SplitAt (d p i).band j) ∧ ∃ K, ∀ i, baseK (d p) (v p) i = K := by
  apply exists_congr
  intro p
  rw [Local,← simultaneous_rules,full_coverage (d p) (c p) (v p) (hv p)]

variable [Fintype Ω]
theorem active_grouped (d : ∀ p i, Native (X p i) m) (v : ∀ p i, Ω → X p i)
    (w : P → G → Ω → ℝ) (b : I → I → G → ℝ) :
    (∃ p, ok p ∧ Local obs msg p ∧
      ∀ u, (∀ i, u i ∈ trained (d p) (v p) i) → Fits (w p) b u) ↔
    ∃ p, ok p ∧ (∀ n, Supplies (obs p n) (msg p n)) ∧
      ∀ K, (∀ i, K i ∈ spectralK (d p) (v p) i) → BlockFits m (w p) b K := by
  apply exists_congr
  intro p
  rw [Local,← simultaneous_rules,population_approx (d p) (v p) (w p) b]

/-- Arbitrary trained sublevel sets, including a learned head, may be
plugged in provided they are nonempty sets of realizable outputs. -/
theorem active_near (U : P → I → Set (Ω → Vec m))
    (w : P → G → Ω → ℝ) (b : I → I → G → ℝ) :
    (∃ p, ok p ∧ Local obs msg p ∧ (∀ i, (U p i).Nonempty) ∧
      ∀ u, (∀ i, u i ∈ U p i) → Fits (w p) b u) ↔
    ∃ p, ok p ∧ (∀ n, Supplies (obs p n) (msg p n)) ∧ (∀ i, (U p i).Nonempty) ∧
      ∀ K, (∀ i, K i ∈ ImageK (U p) i) → BlockFits m (w p) b K := by
  apply exists_congr
  intro p
  rw [Local,← simultaneous_rules,all_block_iff]

end
end Suspension
