import Exposure

/-! Recover a likely prefix from the physical state. The estimate is
defined by the future action, not by access to the realized suffix. -/
namespace Suspension
noncomputable section
open Finset
open scoped Classical
variable {X Z Y D : Type} [Fintype Y]

def miss (ν : Y → ℝ) (g h : Y → D) :=
  ∑ y, if g y=h y then (0:ℝ) else ν y

theorem triangle_miss {ν : Y → ℝ} (k : ∀ y, 0≤ν y) (g h t : Y → D) :
    miss ν g h ≤ miss ν g t + miss ν h t := by
  unfold miss
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have p := k y
  split_ifs with a b c <;> first | linarith | grind

theorem predict_rows {ν : Y → ℝ} (k : ∀ y, 0≤ν y) (rows : X → Y → D)
    (decode : Z → Y → D) [Nonempty X] {L : ℝ} (lo : 0<L)
    (sep : ∀ x x', x≠x' → 1 ≤ L * miss ν (rows x) (rows x')) :
    ∃ guess : Z → X, ∀ x z, (if guess z=x then (0:ℝ) else 1) ≤
      2*L*miss ν (rows x) (decode z) := by
  let close := fun z x => 2*L*miss ν (rows x) (decode z) < 1
  let guess := fun z => if h : ∃ x, close z x then h.choose else Classical.arbitrary X
  refine ⟨guess,fun x z => ?_⟩
  split_ifs with h
  · have w : 0≤miss ν (rows x) (decode z) := by
      unfold miss
      apply sum_nonneg
      intro y _
      split_ifs
      · exact le_rfl
      · exact k y
    exact mul_nonneg (by positivity) w
  by_contra! t
  have a : ∃ u, close z u := ⟨x,t⟩
  have b : 2*L*miss ν (rows (guess z)) (decode z) < 1 := by
    simp only [guess,dite_eq_left a]
    exact a.choose_spec
  have s := sep _ _ h
  have r := mul_le_mul_of_nonneg_left (triangle_miss k (rows (guess z)) (rows x) (decode z)) lo.le
  linarith

theorem predictive_budget [Fintype X] [Fintype Z]
    (mass : X → Z → ℝ) (nn : ∀ x z, 0 ≤ mass x z) (cost : X → Z → ℝ)
    (guess : Z → X) (L : ℝ)
    (h : ∀ x z, (if guess z=x then (0:ℝ) else 1) ≤ 2*L*cost x z) :
    (∑ z, ∑ x, mass x z) - (∑ z, mass (guess z) z)
      ≤ 2*L*(∑ z, ∑ x, mass x z*cost x z) := by
  rw [← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro z _
  have k : (∑ x, mass x z * (if guess z=x then (0:ℝ) else 1)) =
      (∑ x, mass x z)-mass (guess z) z := by
    have m (x) : mass x z * (if guess z=x then (0:ℝ) else 1) =
        mass x z - (if guess z=x then mass x z else 0) := by
      split_ifs <;> simp
    simp [m,sum_sub_distrib]
  rw [← k,mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_left_comm (2*L)]
  exact mul_le_mul_of_nonneg_left (h x z) (nn x z)

theorem approximate_storage [Fintype X] [Fintype Z]
    (mass : X → Z → ℝ) (guess : Z → X) (L e : ℝ)
    (ub : ∀ x z, (Fintype.card X:ℝ)*mass x z ≤ 1)
    (ach : 1-2*L*e ≤ ∑ z, mass (guess z) z) :
    (Fintype.card X:ℝ)*(1-2*L*e) ≤ Fintype.card Z := by
  apply (mul_le_mul_of_nonneg_left ach (Nat.cast_nonneg _)).trans
  rw [mul_sum]
  simpa using (sum_le_sum (s:=univ) (fun z _ => ub (guess z) z))

end
end Suspension
