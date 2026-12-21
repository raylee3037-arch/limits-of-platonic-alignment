import Information

/-! Bessel's inequality for actual finite, weighted frames. It bounds
both the common posterior probes and the low-order part of a tensor power. -/
namespace Recall
noncomputable section
open Finset
variable {M I J : Type} [Fintype M] [Fintype I] [Fintype J]

def corr (p f g : M → ℝ) := ∑ m, p m * f m * g m
def white [DecidableEq I] (p : M → ℝ) (f : I → M → ℝ) :=
  ∀ i j, corr p (f i) (f j) = if i=j then 1 else 0

theorem weighted_bessel [DecidableEq I] (p : M → ℝ) (f : I → M → ℝ)
    (hp : ∀ m, 0 ≤ p m) (hw : white p f) (g : M → ℝ) :
    ∑ i, (corr p (f i) g)^2 ≤ ∑ m, p m * (g m)^2 := by
  let x i := corr p (f i) g
  let v m := ∑ i, x i * f i m
  have e (h : M → ℝ) : corr p v h = ∑ i, x i * corr p (f i) h := by
    unfold corr v
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun m _ => by ring))
  have r (i) : corr p (f i) v = x i := by
    rw [show corr p (f i) v=corr p v (f i) from
      sum_congr rfl (fun m _ => by ring), e]
    simp [hw _ _]
  have a : corr p v v = ∑ i, (x i)^2 := by simp only [e,r,sq]
  have b : corr p v g = ∑ i, (x i)^2 := by rw [e]; simp only [x,sq]
  have c : 0 ≤ (∑ m, p m*(g m)^2) - 2*corr p v g + corr p v v := by
    unfold corr
    rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_nonneg (fun m _ => ?_)
    nlinarith only [mul_nonneg (hp m) (sq_nonneg (g m - v m))]
  rw [a,b] at c
  change ∑ i, (x i)^2 ≤ _
  linarith

theorem low_block_count [DecidableEq I] (p : M → ℝ) (f : I → M → ℝ)
    (z : J → M → ℝ) (g : I → J → ℝ) (r : ℝ)
    (hp : ∀ m, 0 ≤ p m) (hw : white p f)
    (unit : ∀ i, (∑ j, (g i j)^2) ≤ 1)
    (gain : ∀ i, r^2 ≤ (∑ j, g i j * corr p (f i) (z j))^2) :
    (Fintype.card I:ℝ)*r^2 ≤ ∑ m, p m * ∑ j, (z j m)^2 := by
  have step (i : I) : r^2 ≤ ∑ j, (corr p (f i) (z j))^2 := by
    have e := (gain i).trans (sum_mul_sq_le_sq_mul_sq univ (g i)
      (fun j => corr p (f i) (z j)))
    exact e.trans (mul_le_of_le_one_left (sum_nonneg (fun j _ => sq_nonneg _)) (unit i))
  have h := sum_le_sum (s:=univ) (fun i _ => step i)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at h
  refine h.trans ?_
  simp only [mul_sum]
  rw [sum_comm (f:=fun m j => p m * (z j m)^2)]
  exact sum_le_sum (fun j _ => weighted_bessel p f hp hw (z j))

omit [Fintype J] in
theorem high_gain_injection [DecidableEq I] (p : M → ℝ) (f : I → M → ℝ)
    (hp : ∀ m, 0 ≤ p m) (hw : white p f) (u : J → M → ℝ)
    (unit : ∀ j, ∑ m, p m * (u j m)^2 ≤ 1)
    (chosen : I → J) {γ : ℝ} (high : 1 < 2*γ^2)
    (gain : ∀ i, γ^2 ≤ (corr p (f i) (u (chosen i)))^2) :
    Function.Injective chosen := by
  intro i i' eq
  by_contra ne
  let d (a : I) := (corr p (f a) (u (chosen i)))^2
  have a : γ^2 ≤ d i := gain i
  have b : γ^2 ≤ d i' := by unfold d; rw [eq]; exact gain i'
  have c : d i+d i' ≤ ∑ j, d j := by
    have t := sum_le_sum_of_subset_of_nonneg (f:=d)
      (subset_univ ({i,i'} : Finset I)) (fun _ _ _ => sq_nonneg _)
    simpa [ne] using t
  have e : (∑ j, d j) ≤ 1 :=
    (weighted_bessel p f hp hw (u (chosen i))).trans (unit _)
  linarith

theorem strong_pair_excluded {x y γ : ℝ} (a : 1 < 2*γ^2)
    (b : x^2 + y^2 ≤ 1) (e : x^2=y^2) : x^2 < γ^2 := by linarith

theorem phase_square (x y : ℝ) :
    (x+y)^2+(x-y)^2 = 2*(x^2+y^2) := by ring

end
end Recall
