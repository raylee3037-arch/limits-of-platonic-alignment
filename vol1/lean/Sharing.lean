import Cuts
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

/-! Single-copy extraction. The three lists of linear functionals are independent.
The obstruction uses only two eliminations, valid over any field. -/
namespace Blind
noncomputable section
open Finset

variable {I J K : Type} [Fintype I]

def ev (T : Tri I) (x y z : I → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, x i * y j * z k * T i j k

def Gets (T : Tri I) (J : Type) [DecidableEq J] : Prop :=
  ∃ A B C : J → I → ℝ, ∀ i j k, ev T (A i) (B j) (C k) = unit3 i j k

theorem restrict_gets {T : Tri I} [DecidableEq J] [DecidableEq K]
    (h : Gets T J) (e : K ↪ J) : Gets T K := by
  obtain ⟨A,B,C,h⟩ := h
  refine ⟨A ∘ e, B ∘ e, C ∘ e, ?_⟩
  intro i j k
  simpa [unit3, delta, e.injective.eq_iff] using h (e i) (e j) (e k)

variable [DecidableEq I]

theorem pick (T : Tri I) (i j k : I) : ev T (delta i) (delta j) (delta k) = T i j k := by
  simp [ev,delta,ite_mul,mul_ite]

theorem heavy_gets (z : I) (hd : 1 < Fintype.card I) : Gets (heavy z) I := by
  refine ⟨fun i a => (wt z i)⁻¹ * delta i a, delta, delta, ?_⟩
  intro i j k
  have hw : wt z i ≠ 0 := by
    have hn : (1:ℝ) < Fintype.card I := by exact_mod_cast hd
    have hh := weight_sq z i
    intro hh'
    rw [hh'] at hh
    split at hh <;> linarith
  calc
    _ = (wt z i)⁻¹ * ev (heavy z) (delta i) (delta j) (delta k) := by
      simp only [ev, mul_sum, mul_assoc]
    _ = _ := by rw [pick, heavy, ← mul_assoc, inv_mul_cancel₀ hw, one_mul]

def couple (z : I) (x y : I → ℝ) := ∑ i, ∑ j, x i * y j * wire z i j

theorem eval_cw (z : I) (x y w : I → ℝ) :
    ev (cw z) x y w =
    x z * couple z y w + y z * couple z x w + w z * couple z x y := by
  simp only [ev,cw,mul_add,sum_add_distrib]
  simp [delta,ite_mul,mul_ite,← mul_assoc,couple,mul_sum]
  simp only [mul_comm,mul_left_comm]

theorem pivot (a : Fin 4 → ℝ) :
    ∃ p, ∀ i, ∃ u, a i = u * a p := by
  by_cases h : ∃ p, a p ≠ 0
  · obtain ⟨p,hp⟩ := h
    exact ⟨p, fun i => ⟨a i / a p, (div_mul_cancel₀ _ hp).symm⟩⟩
  push Not at h
  exact ⟨0, fun i => ⟨0, by simp [h]⟩⟩

/-- An elementary special case of the diagonal slice-rank bound. -/
theorem block_four (a b c : Fin 4 → ℝ) (X Y Z : Fin 4 → Fin 4 → ℝ)
    (h : ∀ i j k, a i * X j k + b j * Y i k + c k * Z i j = unit3 i j k) : False := by
  obtain ⟨p,hp⟩ := pivot a
  obtain ⟨q,hq⟩ := pivot b
  have outside : ∀ p q : Fin 4, ∃ i j, i ≠ p ∧ i ≠ q ∧ j ≠ p ∧ j ≠ q ∧ i ≠ j := by decide
  obtain ⟨i,j,ip,iq,jp,jq,ij⟩ := outside p q
  have elim (r : Fin 4) (rp : r ≠ p) (rq : r ≠ q) :
      ∃ z : ℝ, ∀ k, k ≠ p → k ≠ q → c k * z = delta r k := by
    obtain ⟨u,hu⟩ := hp r
    obtain ⟨v,hv⟩ := hq r
    refine ⟨Z r r - u * Z p r - v * Z r q + u*v*Z p q, ?_⟩
    intro k kp kq
    have e₁ := h r r k
    have e₂ := h p r k
    have e₃ := h r q k
    have e₄ := h p q k
    simp [hu,hv,unit3,delta,Ne.symm rp,rq,Ne.symm kp] at e₁ e₂ e₃ e₄
    unfold delta
    linear_combination e₁ - u * e₂ - v * e₃ + u*v * e₄
  obtain ⟨s,hs⟩ := elim i ip iq
  obtain ⟨t,ht⟩ := elim j jp jq
  have h₁ := hs i ip iq
  have h₂ := hs j jp jq
  have h₃ := ht j jp jq
  simp [delta,ij] at h₁ h₂ h₃
  rcases h₂ with v | v
  · simp [v] at h₃
  · simp [v] at h₁

theorem cw_no_four (z : I) : ¬ Gets (cw z) (Fin 4) := by
  rintro ⟨A,B,C,h⟩
  refine block_four (fun i => A i z) (fun j => B j z) (fun k => C k z)
    (fun j k => couple z (B j) (C k)) (fun i k => couple z (A i) (C k))
    (fun i j => couple z (A i) (B j)) ?_
  intro i j k
  rw [← eval_cw,h]

theorem cw_bound (z : I) (n : ℕ) (h : Gets (cw z) (Fin n)) : n ≤ 3 := by
  by_contra! hn
  exact cw_no_four z (restrict_gets h (Fin.castLEEmb (show 4 ≤ n by omega)))

theorem cw_three (z : I) (hd : 4 ≤ Fintype.card I) : Gets (cw z) (Fin 3) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3) ≤ Fintype.card {i : I // i ≠ z} by
      rw [Fintype.card_fin, Fintype.card_subtype_compl (fun i => i = z), Fintype.card_subtype_eq]
      omega)
  let r : Fin 3 → I := fun i => (f i).1
  have rinj : Function.Injective r := fun _ _ h => f.injective (Subtype.ext h)
  have rn (i) : r i ≠ z := (f i).2
  refine ⟨fun i => delta (if i = 0 then z else r i),
    fun i => delta (if i = 1 then z else r i),
    fun i => delta (if i = 2 then z else r i), ?_⟩
  intro i j k
  rw [pick]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [cw,wire,unit3,delta,rn,fun i => (rn i).symm,rinj.eq_iff]

end
end Blind
