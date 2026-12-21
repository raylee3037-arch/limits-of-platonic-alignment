import Cyclic
/-! One finite law per history. The weights of the histories sum to the
number of episodes. No independence of the archive posterior is assumed. -/
namespace Recall
noncomputable section
open Finset Real

structure FourLaw (X : Type) [Fintype X] where
  p : X → ℝ
  w : Fin 4 → X → Fin 4
  v : Fin 4 → Fin 4 → Pair4 → ℝ
  u : Fin 4 → Fin 4 → ℝ
  f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ
  nn : ∀ x, 0 ≤ p x
  norm : ∑ x, p x=1
  cyclic : ∀ x, w 0 x+w 1 x+w 2 x+w 3 x=0
  view : ∀ i j, i≠j → PairView p (projectPair w i j) (v i j)
  nu : ∀ i a, 0 ≤ u i a
  tu : ∀ i, ∑ a, u i a=1
  tf : ∀ i j a, ∑ b, f i j a b=1
  forward : ∀ i j, i≠j → ∀ a b, v i j (a,b)=u i a*f i j a b
  back : ∀ i j, i≠j → ∀ b a, v i j (a,b)=u j b*f j i b a

variable {X : Type} [Fintype X]

def loss (v : FourLaw X) :=
  sixSum (fun i j => condDev (v.u i) (v.f i j) + condDev (v.u j) (v.f j i)) / 12

theorem loss_nonneg (v : FourLaw X) : 0 ≤ loss v := by
  have nn (i j) : 0 ≤ condDev (v.u i) (v.f i j) := by
    apply sum_nonneg
    intro a _
    apply mul_nonneg (v.nu i a)
    have t := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin 4 => (1:ℝ)) (v.f i j a)
    simp only [one_mul,one_pow,v.tf,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
    unfold pearson coll
    norm_num at t
    linarith
  unfold loss
  apply div_nonneg _ (by norm_num)
  simp only [sixSum]
  repeat' first | apply nn | apply add_nonneg

theorem cyclic_entropy (v : FourLaw X) :
    5 * log 2 - log (1+30*loss v) ≤ ent v.p := by
  apply history_posterior v.p v.w v.v _ v.nn v.norm v.cyclic v.view (loss_nonneg v)
  have e (i j : Fin 4) (ne : i≠j) :=
    symmetric_edge (v.v i j) (v.u i) (v.u j) (v.f i j) (v.f j i)
      (v.nu i) (v.nu j) (v.tu i) (v.tu j) (v.tf i j) (v.tf j i)
      (v.forward i j ne) (v.back i j ne)
  simp only [loss,sixSum]
  linarith only [e 0 1 (by decide),e 0 2 (by decide),e 0 3 (by decide),
    e 1 2 (by decide),e 1 3 (by decide),e 2 3 (by decide)]

variable {J : Type} [Fintype J]

theorem timeline (v : J → FourLaw X) (w : J → ℝ) {n D : ℝ}
    (nn : ∀ i, 0 ≤ w i) (count : ∑ i, w i=n) (nd : 0 ≤ D)
    (avg : ∑ i, w i * loss (v i) ≤ n*D) :
    n*(5*log 2-log (1+30*D)) ≤ ∑ i, w i * ent (v i).p := by
  have h := sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (cyclic_entropy (v i)) (nn i))
  simp only [mul_sub, sum_sub_distrib,← sum_mul,count] at h
  have e := weighted_log_bound w (fun i => 1+30*loss (v i)) nn
    (fun i _ => by have := loss_nonneg (v i); positivity)
    (show 0 < 1+30*D by positivity) (by
      simp only [mul_add,mul_one, mul_left_comm (w _) 30,sum_add_distrib,← mul_sum,count]
      linarith)
  rw [count] at e
  linarith

theorem archive_total (v : J → FourLaw X) (w : J → ℝ) {n p e R : ℝ}
    (nn : ∀ i, 0 ≤ w i) (count : ∑ i, w i=n) (pos : 0 < p)
    (access : ∑ i, w i * ent (v i).p ≤ R)
    (train : 9 * p^2 * (∑ i, w i * loss (v i)) ≤ 1024 * e^2) :
    n * (5 * log 2) - 30 * (32 * e / (3*p))^2 ≤ R := by
  have step (i) : 5*log 2 - 30*loss (v i) ≤ ent (v i).p := by
    have := loss_nonneg (v i)
    linarith [cyclic_entropy (v i),log_le_sub_one_of_pos
      (show 0 < 1+30*loss (v i) by positivity)]
  have h := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (step i) (nn i))
  simp only [mul_sub,mul_left_comm (w _) 30,sum_sub_distrib,← sum_mul,← mul_sum,count] at h
  have b : ∑ i, w i * loss (v i) ≤ (32 * e / (3*p))^2 := by
    rw [div_pow]
    apply (le_div_iff₀ (by positivity)).2
    linarith
  linarith

end
end Recall
