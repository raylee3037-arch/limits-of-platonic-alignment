import Reset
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

open PhysicalID
variable {W A Y : Type} [Fintype Y]

/-- Acceptance probabilities attainable with ≤ n fresh controlled draws.
An arbitrary finite lottery is allowed at each reached history. -/
inductive Attain (P : W → A → Y → ℝ) : ℕ → (W → ℝ) → Prop
  | done {n : ℕ} {r : ℝ} : r ∈ Set.Icc (0:ℝ) 1 → Attain P n (fun _ => r)
  | mix {n : ℕ} {I : Type} [Fintype I] {p : I → ℝ} (h : Law p) {f : I → W → ℝ} :
      (∀ i, Attain P n (f i)) → Attain P n (fun w => ∑ i, p i * f i w)
  | ask {n : ℕ} (a : A) {f : Y → W → ℝ} :
      (∀ y, Attain P n (f y)) → Attain P (n+1) (fun w => ∑ y, P w a y * f y w)

theorem expect_interval {T : Type} [Fintype T] {p f : T → ℝ} (hp : Law p)
    (hf : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) : (∑ y, p y * f y) ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨sum_nonneg (fun i _ => mul_nonneg (hp.pos i) (hf i).1),?_⟩
  exact (sum_le_sum (fun i _ => mul_le_of_le_one_right (hp.pos i) (hf i).2)).trans hp.total.le

theorem attainable_prob {P : W → A → Y → ℝ} (hp : ∀ w a, Law (P w a))
    {n : ℕ} {f : W → ℝ} (h : Attain P n f) (w : W) : f w ∈ Set.Icc (0:ℝ) 1 := by
  induction h with
  | done p => exact p
  | mix m _ ih => exact expect_interval m ih
  | ask a _ ih => exact expect_interval (hp w a) ih

theorem adaptive_overlap {P : W → A → Y → ℝ} (hp : ∀ w a, Law (P w a))
    {n : ℕ} {f : W → ℝ} (h : Attain P n f) (u v : W)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0:ℝ) 1)
    (common : ∀ a, ρ ≤ ∑ y, min (P u a y) (P v a y)) :
    ρ^n ≤ 1 - f u + f v := by
  induction h with
  | @done n r _ => simpa using (pow_le_one₀ hρ.1 hρ.2 (n:=n))
  | @mix n I _ p hp' g _ ih =>
    calc
      _ = ∑ i, p i * ρ^n := by rw [← sum_mul,hp'.total,one_mul]
      _ ≤ ∑ i, p i * (1 - g i u + g i v) :=
        sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih i) (hp'.pos i))
      _ = _ := by simp only [mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,hp'.total]
  | @ask n a g hs ih =>
    calc
      _ ≤ ∑ y, min (P u a y) (P v a y) * ρ^n := by
        rw [← sum_mul,pow_succ']
        exact mul_le_mul_of_nonneg_right (common a) (pow_nonneg hρ.1 _)
      _ ≤ ∑ y, (P u a y * (1-g y u) + P v a y * g y v) := by
        refine sum_le_sum fun y _ => ?_
        apply (mul_le_mul_of_nonneg_left (ih y)
          (le_min ((hp u a).pos y) ((hp v a).pos y))).trans
        rw [mul_add]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr
            (attainable_prob hp (hs y) u).2))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (attainable_prob hp (hs y) v).1)
      _ = _ := by simp only [mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,(hp u a).total]

def ControlTest (P : W → A → Y → ℝ) (b : W → Prop) (n : ℕ) (α : ℝ) :=
  ∃ f, Attain P n f ∧ ∀ w, (if b w then 1-f w else f w) ≤ α

theorem feedback_needs_gap (P : W → A → Y → ℝ) (hp : ∀ w a, Law (P w a))
    (b : W → Prop) {n : ℕ} {α : ℝ} (ha : α < 1/2) (ha' : 0 ≤ α)
    (h : ControlTest P b n α) : MenuGap P b := by
  obtain ⟨f,hf,ok⟩ := h
  let s : ℝ := (n+1:ℝ)*(Fintype.card Y+1:ℝ)
  have h0 : 0 < s := by unfold s; positivity
  let d := (1-2*α)/(2*s)
  have hd : 0 < d := div_pos (by linarith) (by linarith)
  have id : 2*d*s = 1-2*α := by
    rw [mul_comm 2,mul_assoc]
    exact div_mul_cancel₀ _ (by positivity : 2*s≠0)
  have key : ((n:ℝ)+1)*(Fintype.card Y*(2*d)) < 1-2*α := by
    rw [← id]
    dsimp [s]
    nlinarith [mul_pos (show (0:ℝ) < n+1 by positivity) hd]
  refine ⟨d,hd,fun u v hu hv => ?_⟩
  by_contra! bad
  let δ : ℝ := Fintype.card Y*(2*d)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  change ((n:ℝ)+1)*δ < _ at key
  have hδ' : δ ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hδ]
  have bound : ∀ a, 1-δ ≤ ∑ y, min (P u a y) (P v a y) := by
    intro a
    calc
      _ = ∑ y, (P u a y - 2*d) := by simp [(hp u a).total,sum_sub_distrib,δ]
      _ ≤ _ := sum_le_sum fun y _ => le_min (by linarith)
        (by linarith [(le_abs_self _).trans (bad a y).le])
  have c := adaptive_overlap hp hf u v ⟨by linarith,by linarith⟩ bound
  have l := ok u
  have r := ok v
  simp [hu] at l
  simp [hv] at r
  rw [sub_eq_add_neg 1 δ] at c
  linarith [one_add_mul_le_pow (show -2 ≤ -δ by linarith) n]


variable [Fintype A] [Nonempty A]

theorem implement_logged (P : W → A → Y → ℝ) (n : ℕ) (q : (Fin n → A × Y) → ℝ)
    (hq : ∀ x, q x ∈ Set.Icc (0:ℝ) 1) :
    Attain P n (fun w => ∑ x, runs (logged P w) n x * q x) := by
  induction n with
  | zero =>
    have he : (fun w => ∑ x, runs (logged P w) 0 x * q x) = (fun _ => q (fun i => i.elim0)) := by
      ext w
      rw [Fintype.sum_unique]
      simp only [runs,Finset.univ_eq_empty,prod_empty,one_mul]
      exact congrArg q (Subsingleton.elim _ _)
    rw [he]
    exact Attain.done (hq _)
  | succ n ih =>
    let p : A → ℝ := fun _ => 1 / Fintype.card A
    have hp : Law p := by
      have hn : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
      exact ⟨fun i => div_nonneg zero_le_one hn.le,by simp [p,hn.ne']⟩
    let c := Fin.consEquiv (fun _ : Fin (n+1) => A × Y)
    let g := fun a y w => ∑ x, runs (logged P w) n x * q (c ((a,y),x))
    have he : (fun w => ∑ x, runs (logged P w) (n+1) x * q x) =
        (fun w => ∑ a, p a * (∑ y, P w a y * g a y w)) := by
      ext w
      rw [← c.sum_comp,Fintype.sum_prod_type,Fintype.sum_prod_type]
      apply sum_congr rfl
      intro a _
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      dsimp only [g]
      rw [mul_sum,mul_sum]
      apply sum_congr rfl
      intro x _
      have rc : runs (logged P w) (n+1) (c ((a,y),x)) =
          logged P w (a,y)*runs (logged P w) n x := by
        simp [runs,Fin.prod_univ_succ,c,Fin.consEquiv_apply]
      rw [rc]
      dsimp only [logged,p]
      ring
    rw [he]
    exact Attain.mix hp (fun a => Attain.ask a (fun y =>
      ih (fun x => q (c ((a,y),x))) (fun _ => hq _)))

theorem adaptive_iff (P : W → A → Y → ℝ) (hp : ∀ w a, Law (P w a))
    (b : W → Prop) :
    (∀ α : ℝ, 0 < α → ∃ n, ControlTest P b n α) ↔ MenuGap P b := by
  constructor
  · intro h
    obtain ⟨n,k⟩ := h (1/4) (by norm_num)
    exact feedback_needs_gap P hp b (by norm_num) (by norm_num) k
  · intro h α hα
    obtain ⟨n,q,hq,H⟩ := (reset_iff P hp b).mpr h α hα
    refine ⟨n,_,implement_logged P n q hq,fun w => ?_⟩
    have l := H w
    by_cases hw : b w <;>
      simpa only [risk,hw,↓reduceIte,mul_sub,mul_one,sum_sub_distrib,
        (run_law (logged_law P hp w) n).total] using l

#print axioms implement_logged
#print axioms adaptive_iff
#print axioms expect_interval
#print axioms attainable_prob
#print axioms adaptive_overlap
#print axioms feedback_needs_gap

end
end ActiveID
