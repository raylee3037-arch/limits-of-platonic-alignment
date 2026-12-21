import Kernel

/-! A quantitative posterior bound for one cyclic object. PairView is the
universal integration identity for the two-coordinate push-forward. -/
namespace Recall
noncomputable section
open Finset

variable {X : Type} [Fintype X]
def PairView (p : X → ℝ) (f : X → Pair4) (v : Pair4 → ℝ) :=
  ∀ g : Pair4 → ℝ, (∑ x, p x * g (f x)) = ∑ z, v z * g z

theorem score_push (p : X → ℝ) (f : X → Pair4) (v : Pair4 → ℝ)
    (h : PairView p f v) :
    (∑ x, ∑ y, p x * p y * (kernel (f x - f y):ℝ)) = score v := by
  have sub (x : Pair4) :
      (∑ y, p y * (kernel (x-f y):ℝ)) = ∑ z, v z * (kernel (x-z):ℝ) :=
    h (fun z => (kernel (x-z):ℝ))
  unfold score
  simp only [mul_assoc, ← mul_sum, sub]
  exact h (fun x => ∑ z, v z * (kernel (x-z):ℝ))

def projectPair (w : Fin 4 → X → Fin 4) (i j : Fin 4) (x : X) : Pair4 :=
  (w i x,w j x)

def sixSum (f : Fin 4 → Fin 4 → ℝ) :=
  f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3

def fourBound (p : X → ℝ) (w : Fin 4 → X → Fin 4) :=
  ∑ x, ∑ y, p x*p y * (six (w 0 x-w 0 y) (w 1 x-w 1 y)
      (w 2 x-w 2 y) (w 3 x-w 3 y):ℝ)

theorem cyclic_diagonal (p : X → ℝ) (w : Fin 4 → X → Fin 4)
    (hp : ∀ x, 0 ≤ p x) (ok : ∀ x, w 0 x+w 1 x+w 2 x+w 3 x=0) :
    96 * coll p ≤ fourBound p w := by
  unfold coll fourBound
  rw [mul_sum]
  refine sum_le_sum (fun x _ => ?_)
  let F (y : X) : ℝ := p x*p y * (six (w 0 x-w 0 y) (w 1 x-w 1 y)
      (w 2 x-w 2 y) (w 3 x-w 3 y):ℝ)
  have pos (y : X) : 0 ≤ F y := by
    have e : w 0 x-w 0 y + (w 1 x-w 1 y) + (w 2 x-w 2 y) + (w 3 x-w 3 y)=0 := by
      rw [sub_add_sub_comm,sub_add_sub_comm,sub_add_sub_comm,ok,ok,sub_self]
    have z := group_witness _ _ _ _ e
    have non := (show (0:ℤ) ≤ if _ then (96:ℤ) else 0 from
      by split <;> norm_num).trans z
    exact mul_nonneg (mul_nonneg (hp _) (hp _)) (by exact_mod_cast non)
  have h : 96 * p x ^ 2 = F x := by
    have e : six 0 0 0 0 = 96 := by decide
    simp only [F,sub_self,e,Int.cast_ofNat]; ring
  rw [h]
  exact single_le_sum (f:=F) (fun y _ => pos y) (mem_univ x)

theorem cyclic_six_scores (p : X → ℝ) (w : Fin 4 → X → Fin 4)
    (v : Fin 4 → Fin 4 → Pair4 → ℝ)
    (view : ∀ i j, i≠j → PairView p (projectPair w i j) (v i j)) :
    fourBound p w = sixSum (fun i j => score (v i j)) := by
  have h (i j : Fin 4) (ne : i ≠ j) := score_push p _ _ (view i j ne)
  simp only [sixSum]
  rw [← h 0 1 (by decide),← h 0 2 (by decide),← h 0 3 (by decide),
    ← h 1 2 (by decide),← h 1 3 (by decide),← h 2 3 (by decide)]
  simp only [fourBound, six, Int.cast_add, mul_add, sum_add_distrib,
    projectPair, Prod.mk_sub_mk]

theorem cyclic_collision (p : X → ℝ) (w : Fin 4 → X → Fin 4)
    (v : Fin 4 → Fin 4 → Pair4 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (total : ∑ x, p x=1)
    (ok : ∀ x, w 0 x+w 1 x+w 2 x+w 3 x=0)
    (view : ∀ i j, i≠j → PairView p (projectPair w i j) (v i j)) :
    32 * coll p ≤ 1 + sixSum (fun i j => 16*coll (v i j)-1) := by
  have h (i j : Fin 4) (ne : i≠j) : 8 * score (v i j) ≤ 384 * coll (v i j) - 20 := by
    apply pair_spectral_bound
    have e := view i j ne (fun _ => 1)
    simpa only [mul_one,total] using e.symm
  have d := cyclic_diagonal p w hp ok
  rw [cyclic_six_scores p w v view] at d
  unfold sixSum at *
  linarith only [d,h 0 1 (by decide),h 0 2 (by decide),h 0 3 (by decide),
    h 1 2 (by decide),h 1 3 (by decide),h 2 3 (by decide)]

def pearson (r : Fin 4 → ℝ) := 4 * coll r - 1
def condDev (u : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → ℝ) :=
  ∑ a, u a * pearson (f a)

theorem conditional_pair (v : Pair4 → ℝ) (u : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → ℝ)
    (hu : ∀ i, 0 ≤ u i) (tu : ∑ i, u i = 1)
    (tf : ∀ i, ∑ j, f i j = 1)
    (decomp : ∀ i j, v (i,j) = u i * f i j) :
    16 * coll v - 1 ≤ pearson u + 4 * condDev u f := by
  have ub (i) : u i ≤ 1 :=
    (single_le_sum (f:=u) (fun j _ => hu j) (mem_univ i)).trans_eq tu
  have nn (i) : 0 ≤ pearson (f i) := by
    have t := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin 4 => (1:ℝ)) (f i)
    simp only [one_mul,one_pow,tf,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
    unfold pearson coll
    norm_num at t
    linarith
  have step (i) : 16 * ∑ j, v (i,j)^2 ≤
      4*(u i)^2 + 4*(u i * pearson (f i)) := by
    have le := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (hu i) (ub i)) (nn i)
    simp only [decomp,mul_pow,← mul_sum]
    unfold pearson coll at *
    nlinarith only [le]
  have t := sum_le_sum (s:=univ) (fun i _ => step i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at t
  unfold pearson condDev coll
  rw [Fintype.sum_prod_type]
  unfold pearson coll at *
  linarith

theorem weighted_variance {I : Type} [Fintype I] (p f : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (norm : ∑ i, p i = 1) :
    (∑ i, p i*f i)^2 ≤ ∑ i, p i*(f i)^2 := by
  set m := ∑ i, p i*f i
  have z : 0 ≤ ∑ i, (p i*(f i)^2 - p i*f i*(2*m) + p i*m^2) := by
    refine sum_nonneg (fun i _ => ?_)
    have e := mul_nonneg (hp i) (sq_nonneg (f i-m))
    nlinarith only [e]
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,norm] at z
  change 0 ≤ (∑ i, p i * (f i)^2) - m*(2*m)+1*m^2 at z
  linarith

theorem marginal_pearson (u p : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (norm : ∑ i, p i=1)
    (marg : ∀ i, u i = ∑ j, p j * f j i) :
    pearson u ≤ condDev p f := by
  have e : coll u ≤ ∑ i, p i * coll (f i) := by
    unfold coll
    simp only [mul_sum,marg]
    rw [sum_comm (f:=fun i j => p i * (f i j)^2)]
    exact sum_le_sum (fun i _ => weighted_variance p (fun j => f j i) hp norm)
  unfold pearson condDev
  simp only [pearson, mul_sub, mul_one, mul_left_comm (p _) 4, sum_sub_distrib,
    ← mul_sum,norm]
  linarith

theorem symmetric_edge (v : Pair4 → ℝ) (u p : Fin 4 → ℝ)
    (f g : Fin 4 → Fin 4 → ℝ) (hu : ∀ i, 0 ≤ u i) (hp : ∀ i, 0 ≤ p i)
    (tu : ∑ i, u i=1) (tp : ∑ i, p i=1)
    (tf : ∀ i, ∑ j, f i j=1) (tg : ∀ i, ∑ j, g i j=1)
    (forward : ∀ i j, v (i,j) = u i * f i j)
    (back : ∀ j i, v (i,j) = p j * g j i) :
    2 * (16*coll v-1) ≤ 5 * (condDev u f + condDev p g) := by
  have a := marginal_pearson u p g hp tp (fun i => by
    simp_rw [← back,forward,← mul_sum,tf,mul_one])
  have b := marginal_pearson p u f hu tu (fun j => by
    simp_rw [← forward,back,← mul_sum,tg,mul_one])
  have c := conditional_pair v u f hu tu tf forward
  have d := conditional_pair (fun z => v (z.2,z.1)) p g hp tp tg back
  have eq : coll (fun z : Pair4 => v (z.2,z.1)) = coll v := by
    unfold coll
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    exact sum_comm
  rw [eq] at d
  linarith

theorem history_posterior (p : X → ℝ) (w : Fin 4 → X → Fin 4)
    (v : Fin 4 → Fin 4 → Pair4 → ℝ) (C : ℝ)
    (hp : ∀ x, 0 ≤ p x) (total : ∑ x, p x=1)
    (ok : ∀ x, w 0 x+w 1 x+w 2 x+w 3 x=0)
    (view : ∀ i j, i≠j → PairView p (projectPair w i j) (v i j))
    (nn : 0 ≤ C)
    (cond : sixSum (fun i j => 16*coll (v i j)-1) ≤ 30*C) :
    5 * Real.log 2 - Real.log (1 + 30*C) ≤ ent p :=
  archive_step p hp total nn ((cyclic_collision p w v hp total ok view).trans
    (by linarith only [cond]))

end
end Recall
