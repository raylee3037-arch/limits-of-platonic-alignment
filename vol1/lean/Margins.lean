import Frames

/-! All three coordinate-pair distributions coincide, not just their entropies.
We work with unnormalized squared entries, including those equal to zero. -/
namespace Blind
noncomputable section
open Finset
variable {I : Type} [Fintype I]

def ab (T : Tri I) : Sq I := fun i j => ∑ k, T i j k ^ 2
def ac (T : Tri I) : Sq I := fun i k => ∑ j, T i j k ^ 2
def bc (T : Tri I) : Sq I := fun j k => ∑ i, T i j k ^ 2
def pairs (T : Tri I) := (ab T, ac T, bc T)
def observations (T : Tri I) := (cuts T, pairs T)

variable [DecidableEq I] {z : I} {B C : Sq I}

theorem heavy_entry (z i j k : I) (B C : Sq I) :
    both B C (heavy z) i j k = wt z i * (B j i * C k i) := by
  simp [both,mix,swap,dot,heavy,unit3,delta,mul_ite]
  ring

theorem cw_entry (p : Pair z B C) (i j k : I) :
    both B C (cw z) i j k =
    if i = z then dot (B j) (C k) - 1 else B j i + C k i := by
  by_cases h : i = z
  · subst i
    have e (r : I) : B j r * dot (C k) (cw z z r) =
        B j r * C k r - delta r z := by
      by_cases hr : r = z
      · subst r
        simp [dot,cw_head,wire,delta,p.left.first,p.right.first]
      simp [dot,cw_head,wire,delta,hr,mul_ite]
    change (∑ r, B j r * dot (C k) (cw z z r)) = _
    simp_rw [e]
    simp [sum_sub_distrib,delta,dot]
  · simp [both,mix,swap,dot,cw_tail h,delta,h,mul_add,mul_ite,sum_add_distrib,
      p.left.first,p.right.first,add_comm]

theorem rowsum {B : Sq I} (p : Signs z B) (i : I) :
    ∑ j, B j i = (Fintype.card I : ℝ) * delta z i := by
  simpa [p.first] using p.cols z i

theorem line_sum (p : Pair z B C) (i j : I) :
    (∑ k, (if i = z then dot (B j) (C k) - 1 else B j i + C k i)^2) =
    Fintype.card I * wt z i ^ 2 := by
  rw [weight_sq]
  by_cases h : i = z
  · have hq : ∑ k, dot (B j) (C k) = (Fintype.card I : ℝ) := by
      unfold dot
      rw [sum_comm]
      simp [← mul_sum,rowsum p.right,delta,mul_ite,p.left.first]
    simp only [h,ite_true,sub_sq,p.cross,mul_one,one_pow,sum_add_distrib,sum_sub_distrib,
      ← mul_sum,hq,sum_const,card_univ,nsmul_eq_mul]
    ring
  · simp only [h,ite_false,add_sq,p.left.sign,p.right.sign,sum_add_distrib,
      ← mul_sum,rowsum p.right]
    simp [delta,Ne.symm h]
    ring

theorem pair_swap (p : Pair z B C) : Pair z C B := by
  refine ⟨p.right,p.left,fun i j => ?_⟩
  simpa only [dot,mul_comm] using p.cross j i

theorem first_pairs (p : Pair z B C) :
    ab (both B C (cw z)) = ab (both B C (heavy z)) ∧
    ac (both B C (cw z)) = ac (both B C (heavy z)) := by
  constructor
  · funext i j
    simp only [ab,cw_entry p,line_sum p,heavy_entry,mul_pow,p.left.sign,p.right.sign,
      mul_one,sum_const,card_univ,nsmul_eq_mul]
  · funext i k
    have flip (j : I) : dot (B j) (C k) = dot (C k) (B j) := by simp [dot,mul_comm]
    simp only [ac,cw_entry p,flip,add_comm (B _ i) (C k i),line_sum (pair_swap p),
      heavy_entry,mul_pow,p.left.sign,p.right.sign,mul_one,sum_const,card_univ,nsmul_eq_mul]

theorem last_pair (p : Pair z B C) (j k : I) :
    bc (both B C (cw z)) j k = 3 * ((Fintype.card I : ℝ) - 1) := by
  let q := dot (B j) (C k)
  have e (i : I) : both B C (cw z) i j k ^ 2 =
      2 + 2*(B j i * C k i) + ((q-1)^2-4)*delta i z := by
    rw [cw_entry p]
    by_cases h : i = z
    · subst i
      simp [delta,p.left.first,p.right.first,q]; ring
    · simp [delta,h,add_sq,p.left.sign,p.right.sign]; ring
  have hq : q^2 = Fintype.card I := p.cross j k
  unfold bc
  simp only [e,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  change _ + 2*q + _ = _
  simp [delta]
  nlinarith

theorem heavy_last (p : Pair z B C) (j k : I) :
    bc (both B C (heavy z)) j k = 3 * ((Fintype.card I : ℝ) - 1) := by
  have h (i : I) : wt z i ^ 2 = 2 + ((Fintype.card I : ℝ) - 3)*delta i z := by
    rw [weight_sq]
    by_cases e : i = z <;> simp [e,delta]
    ring
  simp only [bc,heavy_entry,mul_pow,p.left.sign,p.right.sign,mul_one,h,sum_add_distrib,← mul_sum]
  simp [delta]
  ring

theorem indistinguishable (p : Pair z B C) :
    observations (both B C (heavy z)) = observations (both B C (cw z)) := by
  have hg := swap_grams (mix_grams p.left.cols (swap_grams
    (mix_grams p.right.cols (equal_grams z))))
  refine congrArg₂ Prod.mk (cuts_of_grams hg) (congrArg₂ Prod.mk
    (first_pairs p).1.symm (congrArg₂ Prod.mk (first_pairs p).2.symm ?_))
  funext j k
  rw [heavy_last p,last_pair p]

theorem all_scales (n : ℕ) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (T V : Tri A),
      Fintype.card A = 4^(n+1) ∧ observations T = observations V ∧
      Gets T A ∧ Gets V (Fin 3) ∧ ¬ Gets V (Fin 4) := by
  obtain ⟨A,f,d,o,B,C,h,p⟩ := frames n
  have hd : 4 ≤ Fintype.card A := by rw [h,pow_succ]; have := Nat.pow_pos (by decide : 0 < 4) (n := n); omega
  refine ⟨A,f,d,both B C (heavy o),both B C (cw o),h,indistinguishable p,?_,?_,?_⟩
  · exact (both_gets p.left.cols p.right.cols _ _).mpr (heavy_gets o (by omega))
  · exact (both_gets p.left.cols p.right.cols _ _).mpr (cw_three o hd)
  · exact fun h4 => cw_no_four o ((both_gets p.left.cols p.right.cols _ _).mp h4)

end
end Blind
