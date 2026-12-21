import Full
import Mathlib.Tactic.FinCases

/-! Fractional transversals of the cyclic table of order four.
Two atoms with full row mass would block a required line. -/
namespace Relations
open Finset
abbrev Tile := Fin 4 × Fin 4

def lab (s : Tile) (i : Fin 3) : Fin 4 :=
  if i=0 then s.1 else if i=1 then s.2 else -(s.1+s.2)
def apart (s t : Tile) := ∀ i, lab s i ≠ lab t i
instance (s t : Tile) : Decidable (apart s t) := by unfold apart; infer_instance

set_option maxHeartbeats 1600000 in
theorem hole : ∀ s t : Tile, apart s t →
    ∃ (i : Fin 3) (b : Fin 4), lab s i ≠ b ∧ lab t i ≠ b ∧
      ∀ u : Tile, lab u i=b → ¬ (apart s u ∧ apart t u) := by
  decide

noncomputable section
open scoped Classical
variable {w : Tile → ℝ}

def marginal4 (w : Tile → ℝ) :=
  ∀ (i : Fin 3) (b : Fin 4), (∑ u with lab u i=b, w u) = 1/4

theorem heavy_away (nn : ∀ u, 0 ≤ w u) (unif : marginal4 w)
    {s u : Tile} (hs : w s=1/4) (pos : 0<w u) (ne : s≠u) : apart s u := by
  intro i eq
  let S := univ.filter (fun t => lab t i=lab s i)
  have su : {s,u} ⊆ S := by
    intro t h
    rcases (show t=s ∨ t=u by simpa using h) with rfl|rfl <;> simp [S,eq]
  have h := sum_le_sum_of_subset_of_nonneg su (fun t _ _ => nn t)
  rw [sum_insert (by simpa using ne : s ∉ ({u} : Finset Tile)),sum_singleton,
      show ∑ v ∈ S, w v = 1/4 from unif i _,hs] at h
  linarith

theorem one_heavy (nn : ∀ u, 0 ≤ w u) (unif : marginal4 w)
    {s t : Tile} (hs : w s=1/4) (ht : w t=1/4) : s=t := by
  by_contra h
  obtain ⟨i,b,es,et,none⟩ := hole s t (heavy_away nn unif hs (by rw [ht]; norm_num) h)
  have z : (∑ u with lab u i=b, w u)=0 := by
    apply sum_eq_zero
    intro u hu
    have e := (mem_filter.mp hu).2
    rcases (nn u).eq_or_lt with hh|hh
    · exact hh.symm
    exfalso
    exact none u e ⟨heavy_away nn unif hs hh (fun q => es (q.symm ▸ e)),
      heavy_away nn unif ht hh (fun q => et (q.symm ▸ e))⟩
  have hh := unif i b
  linarith

def tiles (w : Tile → ℝ) := univ.filter (fun u => 0<w u)
def occupied (w : Tile → ℝ) (a : Fin 4) := (tiles w).filter (fun u => lab u 0=a)

theorem mass_occupied (nn : ∀ u, 0 ≤ w u) (unif : marginal4 w) (a : Fin 4) :
    (∑ u ∈ occupied w a, w u)=1/4 := by
  rw [← unif 0 a]
  apply sum_subset
  · intro u h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  · intro u h hu
    exact le_antisymm (le_of_not_gt (fun b => hu (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,b⟩,(mem_filter.mp h).2⟩))) (nn _)

theorem row_heavy (nn : ∀ u, 0 ≤ w u) (unif : marginal4 w)
    {a : Fin 4} (h : (occupied w a).card=1) :
    ∃ s, lab s 0=a ∧ w s=1/4 := by
  obtain ⟨s,hs⟩ := card_eq_one.mp h
  have e : s ∈ occupied w a := hs.symm ▸ mem_singleton_self _
  have q := mass_occupied nn unif a
  rw [hs,sum_singleton] at q
  exact ⟨s,(mem_filter.mp e).2,q⟩

theorem cyclic_seven (nn : ∀ u, 0 ≤ w u) (unif : marginal4 w) :
    7 ≤ (tiles w).card := by
  have base (a : Fin 4) : 1 ≤ (occupied w a).card := by
    have z := mass_occupied nn unif a
    by_contra! hh
    rw [card_eq_zero.mp (show (occupied w a).card=0 by omega),sum_empty] at z
    norm_num at z
  have size : ∑ a, (occupied w a).card = (tiles w).card := by
    exact (card_eq_sum_card_fiberwise (s:=tiles w) (t:=univ)
      (f:=fun u => lab u 0) (fun _ _ => mem_univ _)).symm
  rw [← size]
  by_cases e : ∃ a, (occupied w a).card=1
  · obtain ⟨a,h⟩ := e
    obtain ⟨s,r,hs⟩ := row_heavy nn unif h
    have lb (b : Fin 4) : (if b=a then 1 else 2) ≤ (occupied w b).card := by
      split
      · exact base b
      · rename_i ne
        have k := base b
        by_contra! g
        obtain ⟨t,hb,ht⟩ := row_heavy nn unif (show (occupied w b).card=1 by omega)
        exact ne (hb.symm.trans ((congrArg (fun u => lab u 0) (one_heavy nn unif ht hs)).trans r))
    apply le_trans _ (sum_le_sum (fun b _ => lb b))
    fin_cases a <;> decide
  · push Not at e
    have b (a : Fin 4) : 2 ≤ (occupied w a).card := by have := base a; have := e a; omega
    exact le_trans (by decide : 7 ≤ ∑ _ : Fin 4, 2) (sum_le_sum (fun a _ => b a))

end

def witness (s : Tile) : ℕ :=
  if s=(3,3) then 2 else if s ∈ ([(0,0),(0,1),(1,0),(1,2),(2,1),(2,2)] : List Tile)
  then 1 else 0

theorem witness_mass : ∀ i : Fin 3, ∀ a : Fin 4,
    (∑ s with lab s i=a, witness s) = 2 := by decide

theorem witness_size : (univ.filter (fun s => 0<witness s)).card=7 := by decide

theorem cyclic_attains : ∃ w, (∀ u, 0≤w u) ∧ marginal4 w ∧ (tiles w).card=7 := by
  refine ⟨fun s => (witness s:ℝ)/8,fun s => by positivity,?_,?_⟩
  · intro i a
    rw [← sum_div,← Nat.cast_sum,witness_mass]
    norm_num
  · have z s : 0 < (witness s:ℝ)/8 ↔ 0 < witness s := by simp
    simpa only [tiles,z] using witness_size

end Relations
