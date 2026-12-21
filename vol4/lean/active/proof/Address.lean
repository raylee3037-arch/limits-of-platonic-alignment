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

/-! k binary answers, an internal state and one terminal action.
No independent side channel to the terminal action. -/
variable {J M : Type} [Fintype J] [Fintype M]

def hits (k : ℕ) (history : J → Fin k → Bool)
    (encode : (Fin k → Bool) → M) (arm : M → J) : Finset J :=
  univ.filter (fun j => arm (encode (history j)) = j)

theorem hit_cap (k : ℕ) (history : J → Fin k → Bool)
    (encode : (Fin k → Bool) → M) (arm : M → J) :
    #(hits k history encode arm) ≤ min (Fintype.card J) (min (2^k) (Fintype.card M)) := by
  let s := hits k history encode arm
  have get (j : J) (h : j ∈ s) : arm (encode (history j)) = j := (mem_filter.mp h).2
  refine le_min (card_le_univ _) (le_min ?_ ?_)
  · have inj : Set.InjOn history (s : Set J) := by
      intro i hi j hj e
      rw [← get i hi,e,get j hj]
    have h := card_le_univ (s.image history)
    rw [card_image_of_injOn inj] at h
    simpa using h
  · have inj : Set.InjOn (encode ∘ history) (s : Set J) := by
      intro i hi j hj e
      exact (get i hi).symm.trans ((congrArg arm e).trans (get j hj))
    have h := card_le_univ (s.image (encode ∘ history))
    rw [card_image_of_injOn inj] at h
    exact h

theorem full_address (k : ℕ) (history : J → Fin k → Bool)
    (encode : (Fin k → Bool) → M) (arm : M → J)
    (h : ∀ j, arm (encode (history j)) = j) :
    Fintype.card J ≤ 2^k ∧ Fintype.card J ≤ Fintype.card M := by
  have e : hits k history encode arm = univ := by ext;simp [hits,h]
  have H := hit_cap k history encode arm
  rw [e,card_univ] at H
  exact le_min_iff.mp (le_min_iff.mp H).2

/-- For each miss the two opposite labels give the same transcript.
The sum of their error probabilities is one even for a randomized vote. -/
theorem paired_misses (H : Finset J) (u v : J → ℝ)
    (miss : ∀ j, j ∉ H → u j + v j = 1)
    (ok : ∀ j, 0 ≤ u j + v j) :
    (Fintype.card J:ℝ)-H.card ≤ ∑ j, (u j+v j) := by
  calc
    _ = ∑ j : J, ((1:ℝ)-(if j ∈ H then 1 else 0)) := by
      rw [sum_sub_distrib,← sum_filter]
      simp
    _ ≤ _ := sum_le_sum fun j _ => by
      by_cases hj : j ∈ H
      · simpa [hj] using ok j
      · simp [hj,miss j hj]

/-- A common mixed tree cannot give a lower worst risk than the
uniform-address lower bound certified separately at each seed. -/
theorem seed_lower {I : Type} [Fintype I] (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1)
    (e : I → J → ℝ) (r α : ℝ)
    (h : ∀ i, r ≤ ∑ j, e i j) (risk : ∀ j, ∑ i, p i*e i j ≤ 2*α) :
    r ≤ (Fintype.card J:ℝ)*(2*α) := by
  calc
    _ = ∑ i, p i*r := by rw [← sum_mul,one,one_mul]
    _ ≤ ∑ i, p i*(∑ j, e i j) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)
    _ ≤ _ := by
      simp only [mul_sum]
      rw [sum_comm]
      simpa using sum_le_sum (s := univ) fun j _ => risk j

#print axioms hit_cap
#print axioms full_address
#print axioms paired_misses
#print axioms seed_lower

end
end ActiveID
