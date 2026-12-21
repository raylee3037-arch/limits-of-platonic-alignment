import Testing
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace PhysicalID
noncomputable section
open Finset
open scoped Classical InnerProductSpace

/-! Repeated, independently reset finite observations. No finiteness on the
mechanism family. A single observation can itself be a multi-port trajectory. -/
variable {T W : Type} [Fintype T]

structure Law (p : T → ℝ) : Prop where
  pos : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

def runs (p : T → ℝ) (n : ℕ) (x : Fin n → T) : ℝ := ∏ i, p (x i)

theorem run_law {p : T → ℝ} (hp : Law p) (n : ℕ) : Law (runs p n) where
  pos x := prod_nonneg (fun i _ => hp.pos (x i))
  total := by
    unfold runs
    rw [← Fintype.prod_sum (fun (_ : Fin n) (t : T) => p t)]
    simp [hp.total]

theorem run_dist {p q : T → ℝ} (hp : Law p) (hq : Law q) (n : ℕ) :
    ∑ x, |runs p n x - runs q n x| ≤ (n:ℝ) * (∑ t, |p t - q t|) := by
  induction n with
  | zero => simp [runs]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => T)).sum_comp, Fintype.sum_prod_type]
    have rc (m : T → ℝ) (a : T) (x : Fin n → T) :
        runs m (n+1) (Fin.consEquiv (fun _ : Fin (n+1) => T) (a,x)) =
        m a * runs m n x := by
      simp [runs, Fin.prod_univ_succ, Fin.consEquiv_apply]
    calc
      _ ≤ ∑ a, ∑ x, (p a * |runs p n x - runs q n x| +
          |p a - q a| * runs q n x) := by
        refine sum_le_sum fun a _ => sum_le_sum fun x _ => ?_
        rw [rc, rc]
        have e := abs_add_le (p a * (runs p n x - runs q n x)) ((p a-q a)*runs q n x)
        rw [abs_mul, abs_mul, abs_of_nonneg (hp.pos a),
          abs_of_nonneg ((run_law hq n).pos x)] at e
        convert e using 2
        ring
      _ ≤ _ := by
        simp only [sum_add_distrib, ← mul_sum, (run_law hq n).total, mul_one,
          ← sum_mul, hp.total, one_mul, Nat.cast_succ]
        linarith

/-- The exact unnormalized variance of an empirical linear statistic. -/
theorem run_variance {p : T → ℝ} (hp : Law p) (f : T → ℝ)
    (hf : ∑ t, p t * f t = 0) (n : ℕ) :
    ∑ x, runs p n x * (∑ i, f (x i))^2 = (n:ℝ) * ∑ t, p t * f t ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => T)).sum_comp,
      Fintype.sum_prod_type_right]
    have hh (x : Fin n → T) : ∑ a, runs p (n+1) ((Fin.consEquiv
        (fun _ : Fin (n+1) => T)) (a,x)) *
        (∑ i, f ((Fin.consEquiv (fun _ : Fin (n+1) => T)) (a,x) i))^2 =
        (∑ a, p a * f a ^ 2) * runs p n x + runs p n x * (∑ i, f (x i))^2 := by
      simp only [runs, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.consEquiv_apply,
        Fin.cons_zero, Fin.cons_succ]
      generalize (∏ i, p (x i)) = c
      generalize (∑ i, f (x i)) = d
      calc
        _ = ∑ a, (p a * f a ^ 2 * c + (p a * f a) * (2*c*d) + p a * (c*d^2)) := by
          apply sum_congr rfl
          intro a _
          ring
        _ = _ := by rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul,
            hf, hp.total]; ring
    simp_rw [hh]
    rw [sum_add_distrib, ← mul_sum, (run_law hp n).total, ih, Nat.cast_succ]
    ring

def dev (p : T → ℝ) {n : ℕ} (x : Fin n → T) (t : T) : ℝ :=
  ∑ i, ((if x i = t then (1:ℝ) else 0) - p t)

theorem empirical_bound {p : T → ℝ} (h : Law p) (n : ℕ) :
    ∑ x, runs p n x * ∑ t, dev p x t ^ 2 ≤ (n:ℝ) := by
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ t, (n:ℝ)*p t := by
      apply sum_le_sum
      intro t _
      let f (u : T) := (if u=t then (1:ℝ) else 0) - p t
      have hz : ∑ u, p u * f u = 0 := by
        simp [f, mul_sub, sum_sub_distrib, ← sum_mul, h.total, mul_ite]
      have hv : ∑ u, p u * f u ^ 2 ≤ p t := by
        have e : ∀ u, p u * f u ^ 2 =
            (if u=t then p u * (1-2*p t) else 0) + p u * (p t)^2 := by
          intro u
          by_cases he : u=t <;> simp [f,he]
          ring
        simp_rw [e]
        rw [sum_add_distrib, Fintype.sum_ite_eq', ← sum_mul, h.total]
        nlinarith [sq_nonneg (p t)]
      exact (run_variance h f hz n).le.trans (mul_le_mul_of_nonneg_left hv (by positivity))
    _ = _ := by rw [← mul_sum, h.total, mul_one]

def CanTest (P : W → T → ℝ) (yes : W → Prop) (n : ℕ) (a : ℝ) : Prop :=
  ∃ q : (Fin n → T) → ℝ, (∀ x, q x ∈ Set.Icc (0:ℝ) 1) ∧
    ∀ w, risk (fun u => runs (P u) n) yes q w ≤ a

def Separated (P : W → T → ℝ) (yes : W → Prop) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ u v, yes u → ¬yes v → ∃ i, 2*d ≤ |P u i - P v i|

theorem test_needs_gap (P : W → T → ℝ) (hp : ∀ w, Law (P w))
    (yes : W → Prop) {n : ℕ} {a : ℝ} (ha : a < 1/2) (ok : CanTest P yes n a) :
    Separated P yes := by
  obtain ⟨q,hq,H⟩ := ok
  let b := (n:ℝ)*Fintype.card T
  have hb : 0 ≤ b := by unfold b; positivity
  let d := (1-2*a)/(2*(b+1))
  have hd : 0 < d := div_pos (by linarith) (by linarith)
  refine ⟨d,hd,fun u v hu hv => ?_⟩
  have l := H u
  have r := H v
  simp only [risk, hu, hv, ↓reduceIte, mul_sub, mul_one, sum_sub_distrib,
    (run_law (hp u) n).total] at l r
  have bound :
      (∑ x, runs (P u) n x * q x) - (∑ x, runs (P v) n x * q x)
      ≤ (n:ℝ) * (∑ t, |P u t - P v t|) := by
    rw [← sum_sub_distrib]
    apply le_trans _ (run_dist (hp u) (hp v) n)
    apply sum_le_sum
    intro x _
    rw [← sub_mul]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hq x).1).trans
      (mul_le_of_le_one_right (abs_nonneg _) (hq x).2)
  by_contra! bad
  have b0 : (∑ i, |P u i - P v i|) ≤ Fintype.card T * (2*d) := by
    simpa using (sum_le_sum (s := univ) (fun i _ => (bad i).le))
  have b1 := bound.trans (mul_le_mul_of_nonneg_left b0 (Nat.cast_nonneg n))
  have e : d*(2*(b+1)) = 1-2*a := div_mul_cancel₀ _ (by linarith : 2*(b+1)≠0)
  dsimp [b] at e
  linarith

theorem gap_gives_test (P : W → T → ℝ) (hp : ∀ w, Law (P w))
    (yes : W → Prop) {d a : ℝ} (hd : 0 < d)
    (gap : ∀ u v, yes u → ¬yes v → ∃ i, 2*d ≤ |P u i - P v i|)
    {n : ℕ} (hn : 0 < (n:ℝ)) (budget : 1 ≤ (n:ℝ)*d^2*a) :
    CanTest P yes n a := by
  let close (w : W) (x : Fin n → T) := ∀ t, |dev (P w) x t| < n*d
  let q (x : Fin n → T) := if ∃ u, yes u ∧ close u x then (1:ℝ) else 0
  have good (w : W) (x : Fin n → T) (h : close w x) :
      q x = (if yes w then (1:ℝ) else 0) := by
    have e : (∃ u, yes u ∧ close u x) ↔ yes w := by
      constructor
      · rintro ⟨u,hu,k⟩
        by_contra hw
        obtain ⟨i,hi⟩ := gap u w hu hw
        have id : dev (P w) x i - dev (P u) x i = (n:ℝ)*(P u i-P w i) := by
          simp [dev, sum_sub_distrib]
          ring
        have le := abs_sub (dev (P w) x i) (dev (P u) x i)
        rw [id,abs_mul,abs_of_pos hn] at le
        nlinarith [mul_le_mul_of_nonneg_left hi hn.le, h i,k i]
      · exact fun hw => ⟨w,hw,h⟩
    simp only [q, e]
  refine ⟨q,fun x => ?_,fun w => ?_⟩
  · unfold q
    split <;> norm_num
  let cost (x : Fin n → T) := if yes w then 1-q x else q x
  have hc (x : Fin n → T) : cost x * ((n:ℝ)*d)^2 ≤ ∑ i, dev (P w) x i ^ 2 := by
    by_cases h : close w x
    · have hz : cost x = 0 := by unfold cost; rw [good w x h]; split <;> norm_num
      rw [hz,zero_mul]
      exact sum_nonneg (fun _ _ => sq_nonneg _)
    · unfold close at h
      push Not at h
      obtain ⟨i,hi⟩ := h
      have hle : cost x ≤ 1 := by unfold cost q; split <;> split <;> norm_num
      have e1 := mul_le_of_le_one_left (sq_nonneg ((n:ℝ)*d)) hle
      refine e1.trans (le_trans ?_ (single_le_sum
        (f := fun j => dev (P w) x j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)))
      simpa only [sq_abs] using pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)*d) hi 2
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((n:ℝ)*d)^2)
  calc
    _ ≤ ∑ x, runs (P w) n x * ∑ t, dev (P w) x t ^ 2 := by
      unfold risk
      rw [sum_mul]
      apply sum_le_sum
      intro x _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc x) ((run_law (hp w) n).pos x)
    _ ≤ (n:ℝ) := empirical_bound (hp w) n
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left budget hn.le]

theorem uniform_iff (P : W → T → ℝ) (hp : ∀ w, Law (P w)) (yes : W → Prop) :
    (∀ a : ℝ, 0 < a → ∃ n, CanTest P yes n a) ↔ Separated P yes := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := h (1/4) (by norm_num)
    exact test_needs_gap P hp yes (by norm_num) hn
  · rintro ⟨d,hd,gap⟩ a ha
    obtain ⟨n,hn⟩ := exists_nat_gt (1/(d^2*a))
    refine ⟨n,gap_gives_test P hp yes hd gap (lt_trans (by positivity) hn) ?_⟩
    rw [mul_assoc]
    exact ((div_lt_iff₀ (by positivity : 0 < d^2*a)).mp hn).le

#print axioms run_law
#print axioms run_dist
#print axioms run_variance
#print axioms empirical_bound
#print axioms test_needs_gap
#print axioms gap_gives_test
#print axioms uniform_iff

end
end PhysicalID
