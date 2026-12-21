import ApproxRows
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Fin

/-! Hidden flat/carry mode. Z is the set of public cells that contain
at least one zero row. k is their number. The two terms in the observable
binary covariance are the persistent device and the persistent digit. -/
namespace Suspension
noncomputable section
open Finset Function
open scoped Classical

theorem probe_decides (m : Bool) :
    (if (if m then (1:ℕ) else 0)=0 then false else true) = m := by
  cases m <;> decide

theorem digit_variance (p : Fin 6 → ℝ) (q : ℝ) (mass : ∑ i, p i=6*q)
    (zero : p 0=1) :
    6*(1-q)^2 ≤ 5*∑ i, (p i-q)^2 := by
  have e : (∑ i : Fin 5, (p i.succ-q))= -(1-q) := by
    rw [Fin.sum_univ_succ,zero] at mass
    rw [sum_sub_distrib]
    simp
    linarith
  have h := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun i : Fin 5 => p i.succ-q)
  rw [e] at h
  rw [Fin.sum_univ_succ,zero]
  simp only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at h
  linarith

def modeCov (q s : ℝ) (p : Fin 6 → ℝ) :=
  (1-q)^2/4 + s/12 * ∑ i, (p i-q)^2

theorem indicator_lower (p : Fin 6 → ℝ) (q s : ℝ) (hs : 0≤s) (mass : ∑ i, p i=6*q)
    (zero : p 0=1) :
    (1+2*s/5)*(1-q)^2/4 ≤ modeCov q s p := by
  unfold modeCov
  linear_combination (s/60) * digit_variance p q mass zero

theorem active_threshold (p : Fin 6 → ℝ) (q : ℝ) (mass : ∑ i, p i=6*q)
    (zero : p 0=1) (hq : q≤1)
    (good : q<1 → modeCov q (3/4) p < (3/8)*((1-q^2)/4)) :
    37 < 67*q := by
  rcases hq.eq_or_lt with t|t
  · linarith
  have u := (indicator_lower p q (3/4) (by norm_num) mass zero).trans_lt (good t)
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hq)
  linarith

/-- Choosing one slot per positive row and one per marked public cell
uses disjoint sets, even if a row has multiple stochastic encodings. -/
theorem row_and_cell_count {X A B K : Type} [Fintype X] [Fintype A] [Fintype B] [Fintype K]
    (f : X → A × B) (a : K → A) (s : K → B)
    (hf : Injective f) (ha : Injective a)
    (apart : ∀ x i, f x ≠ (a i,s i)) :
    Fintype.card X + Fintype.card K ≤ Fintype.card A * Fintype.card B := by
  let g : X ⊕ K → A × B := Sum.elim f (fun i => (a i,s i))
  have h : Injective g := by
    rintro (x|i) (y|j) e
    · exact congrArg Sum.inl (hf e)
    · exact False.elim (apart x j e)
    · exact False.elim (apart y i e.symm)
    · exact congrArg Sum.inr (ha (congrArg Prod.fst e))
  simpa only [Fintype.card_sum,Fintype.card_prod] using Fintype.card_le_of_injective g h

theorem marked_capacity {X K B : Type} [Fintype X] [Fintype K] [Fintype B]
    (f : X → K × B) (s : K → B) (hf : Injective f)
    (apart : ∀ x i, f x ≠ (i,s i)) :
    Fintype.card X + Fintype.card K ≤ Fintype.card K * Fintype.card B :=
  row_and_cell_count f id s hf injective_id apart

theorem need_twenty_four {q : ℝ} (h : 37<67*q) {m : ℕ} (capacity : 60*q ≤ 10+m) :
    24 ≤ m := by
  by_contra! he
  have r : (m:ℝ) ≤ 23 := by exact_mod_cast (show m≤23 by omega)
  linarith

/-- Non-dominated prices use (total slots, withheld slots). The
separate raw 60-state bound matters for b at least four. -/
theorem mode_frontier {k m e b : ℕ} (minSlots : 60 ≤ e*b)
    (extra : 50+k≤e*b) (mark : m+k≤k*b) (need : 24≤m) :
    (2≤b ∧ 74≤e*b) ∨ (3≤b ∧ 63≤e*b) ∨ (4≤b ∧ 60≤e*b) := by
  rcases le_or_gt 4 b with d|d
  · exact Or.inr (Or.inr ⟨d,minSlots⟩)
  interval_cases b <;> omega

theorem calibration_lower {p : Fin 6 → ℝ} {q : ℝ} (mass : ∑ i, p i=6*q)
    (zero : p 0=1) (hq : q≤1)
    (good : q<1 → modeCov q (3/4) p < (3/8)*((1-q^2)/4))
    {k m e b : ℕ} (minSlots : 60 ≤ e*b) (extra : 50+k≤e*b) (mark : m+k≤k*b)
    (capacity : 60*q ≤ 10+m) :
    (2≤b ∧ 74≤e*b) ∨ (3≤b ∧ 63≤e*b) ∨ (4≤b ∧ 60≤e*b) :=
  mode_frontier minSlots extra mark
    (need_twenty_four (active_threshold p q mass zero hq good) capacity)

end
end Suspension
