import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Common local functions on overlapping supports.
The finite-alphabet scalar result uses true means and variances. -/
namespace StableViews
noncomputable section
open Finset
variable {J X Y : Type}

theorem glue_iff [Nonempty Y] (D : J → Set X) (u : J → X → Y) :
    (∃ f : X → Y, ∀ e x, x ∈ D e → f x = u e x) ↔
    ∀ i j x, x ∈ D i → x ∈ D j → u i x = u j x := by
  classical
  constructor
  · rintro ⟨f,h⟩ i j x hi hj
    exact (h i x hi).symm.trans (h j x hj)
  intro h
  let f := fun x => if hw : ∃ i, x ∈ D i then u hw.choose x else Classical.ofNonempty
  refine ⟨f,fun e x hx => ?_⟩
  have he : ∃ i, x ∈ D i := ⟨e,hx⟩
  unfold f
  rw [dite_eq_left he]
  exact h _ _ _ he.choose_spec hx

theorem calibrated_glue_iff [Nonempty Y] {C : Type}
    (D : J → Set X) (u : J → X → Y) (ok : C → Prop)
    (recover : C → J → Y → Y) :
    (∃ (p : C) (f : X → Y), ok p ∧ ∀ e x, x ∈ D e → f x = recover p e (u e x)) ↔
    ∃ p : C, ok p ∧ ∀ i j x, x ∈ D i → x ∈ D j →
      recover p i (u i x) = recover p j (u j x) := by
  constructor
  · rintro ⟨p,f,hp,h⟩
    exact ⟨p,hp,(glue_iff D (fun e x => recover p e (u e x))).mp ⟨f,h⟩⟩
  rintro ⟨p,hp,h⟩
  obtain ⟨f,hf⟩ := (glue_iff D (fun e x => recover p e (u e x))).mpr h
  exact ⟨p,f,hp,hf⟩

section Scalar
variable [Fintype X]

def average (p f : X → ℝ) := ∑ x, p x * f x
def variance (p f : X → ℝ) := ∑ x, p x * (f x - average p f)^2
def standardized (p u : X → ℝ) : Prop :=
  average p u = 0 ∧ ∑ x, p x * (u x)^2 = 1

theorem recover_moments (p f u : X → ℝ) (hp : ∑ x, p x = 1) (hu : standardized p u)
    (s b : ℝ) (h : ∀ x, p x ≠ 0 → f x = s * u x + b) :
    average p f = b ∧ variance p f = s^2 := by
  have hm : average p f = b := calc
    _ = ∑ x, (s * (p x * u x) + p x * b) := by
      apply sum_congr rfl
      intro x _
      by_cases he : p x = 0
      · simp [he]
      · rw [h x he]; ring
    _ = s * average p u + (∑ x, p x) * b := by
      rw [sum_add_distrib,← mul_sum,← sum_mul]; rfl
    _ = _ := by rw [hu.1,hp]; ring
  refine ⟨hm,?_⟩
  unfold variance
  rw [hm]
  calc
    _ = ∑ x, s^2 * (p x * (u x)^2) := by
      apply sum_congr rfl
      intro x _
      by_cases he : p x = 0
      · simp [he]
      · rw [h x he]; ring
    _ = _ := by rw [← mul_sum,hu.2,mul_one]

theorem overlap_iff (p u : J → X → ℝ) (hp : ∀ e, ∑ x, p e x = 1)
    (hu : ∀ e, standardized (p e) (u e)) :
    (∃ (f : X → ℝ) (s : J → ℝ), ∀ e, 0 < s e ∧ variance (p e) f = (s e)^2 ∧
      ∀ x, p e x ≠ 0 → (f x - average (p e) f) / s e = u e x) ↔
    (∃ (s b : J → ℝ), (∀ e, 0 < s e) ∧ ∀ i j x, p i x ≠ 0 → p j x ≠ 0 →
       s i * u i x + b i = s j * u j x + b j) := by
  constructor
  · rintro ⟨f,s,h⟩
    have he : ∀ e x, p e x ≠ 0 → f x = s e * u e x + average (p e) f := by
      intro e x hx
      have t := (div_eq_iff (h e).1.ne').mp ((h e).2.2 x hx)
      linarith
    exact ⟨s,fun e => average (p e) f,fun e => (h e).1,fun i j x hi hj =>
      (he i x hi).symm.trans (he j x hj)⟩
  rintro ⟨s,b,hs,h⟩
  obtain ⟨f,hf⟩ := (glue_iff (fun e => {x | p e x ≠ 0})
    (fun e x => s e * u e x + b e)).mpr h
  refine ⟨f,s,fun e => ?_⟩
  obtain ⟨hmean,hvar⟩ := recover_moments _ _ _ (hp e) (hu e) (s e) (b e) (hf e)
  refine ⟨hs e,hvar,fun x hx => ?_⟩
  rw [hf e x hx,hmean,add_sub_cancel_right,div_eq_iff (hs e).ne']
  exact mul_comm _ _
end Scalar

def transition (s b : J → ℝ) (i j : J) (x : ℝ) := (s i*x + b i - b j) / s j

theorem transition_comp (s b : J → ℝ) (hs : ∀ i, 0 < s i) (i j k : J) (x : ℝ) :
    transition s b j k (transition s b i j x) = transition s b i k x := by
  unfold transition
  rw [mul_div_cancel₀ _ (hs j).ne']
  ring

theorem transition_self (s b : J → ℝ) (hs : ∀ i, 0 < s i) (i : J) (x : ℝ) :
    transition s b i i x = x := by
  unfold transition
  rw [add_sub_cancel_right,mul_div_cancel_left₀ _ (hs i).ne']

theorem affine_unique (a b c d x y : ℝ) (h : x ≠ y)
    (hx : a*x+b = c*x+d) (hy : a*y+b = c*y+d) : a = c ∧ b = d := by
  have ht : (a-c)*(x-y) = 0 := by nlinarith
  have he := sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr h))
  rw [he] at hx
  exact ⟨he,add_left_cancel hx⟩

end
end StableViews

#print axioms StableViews.glue_iff
#print axioms StableViews.calibrated_glue_iff
#print axioms StableViews.recover_moments
#print axioms StableViews.overlap_iff
#print axioms StableViews.transition_comp
#print axioms StableViews.transition_self
#print axioms StableViews.affine_unique
