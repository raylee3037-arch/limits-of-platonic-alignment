import History
/-! A random pair or the entire four-letter answer, conditional on a reached
prefix. Finite lower bound for the partially disclosed history experiment. -/
namespace Recall
noncomputable section
open Finset Real
variable {X J : Type} [Fintype X] [Fintype J]

def pairInformation (v : FourLaw X) :=
  sixSum (fun i j => ent (v.v i j))/6

def disclosed (v : FourLaw X) (θ : ℝ) :=
  (1-θ)*pairInformation v + θ*ent v.p

theorem pair_tangent (v : FourLaw X) (i j : Fin 4) (ne : i≠j) :
    4*log 2-(16*coll (v.v i j)-1) ≤ ent (v.v i j) := by
  have pos (z : Pair4) : 0 ≤ v.v i j z := by
    have e := v.view i j ne (fun a => if a=z then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at e
    rw [← e]
    exact sum_nonneg (fun x _ => by split <;> simp [v.nn])
  have mass : ∑ z, v.v i j z=1 := by
    simpa only [mul_one,v.norm] using (v.view i j ne (fun _ => 1)).symm
  have e (z : Pair4) :
      v.v i j z * log (v.v i j z) ≤
      16*(v.v i j z)^2 - v.v i j z * (1+4*log 2) := by
    rcases (pos z).eq_or_lt with a|a
    · rw [← a]; simp
    have h := log_le_sub_one_of_pos (show 0 < 2^4 * v.v i j z by positivity)
    rw [log_mul (by norm_num) a.ne',log_pow] at h
    norm_num at h
    nlinarith only [mul_le_mul_of_nonneg_left h a.le]
  have h := sum_le_sum (s:=univ) (fun z _ => e z)
  rw [sum_sub_distrib,← mul_sum,← sum_mul,mass] at h
  unfold coll ent
  linarith only [h]

theorem partial_pair_price (v : FourLaw X) :
    4*log 2-5*loss v ≤ pairInformation v := by
  have e (i j : Fin 4) (ne : i≠j) :
      8*log 2-5*(condDev (v.u i) (v.f i j)+condDev (v.u j) (v.f j i)) ≤
      2*ent (v.v i j) := by
    have t := symmetric_edge (v.v i j) (v.u i) (v.u j) (v.f i j) (v.f j i)
      (v.nu i) (v.nu j) (v.tu i) (v.tu j) (v.tf i j) (v.tf j i)
      (v.forward i j ne) (v.back i j ne)
    linarith only [t,pair_tangent v i j ne]
  simp only [pairInformation,loss,sixSum]
  linarith only [e 0 1 (by decide),e 0 2 (by decide),e 0 3 (by decide),
    e 1 2 (by decide),e 1 3 (by decide),e 2 3 (by decide)]

theorem partial_price (v : FourLaw X) {θ : ℝ} (low : 0 ≤ θ) (high : θ ≤ 1) :
    (4+θ)*log 2-(5+25*θ)*loss v ≤ disclosed v θ := by
  have := loss_nonneg v
  have full : 5*log 2 - 30*loss v ≤ ent v.p := by
    linarith only [cyclic_entropy v,log_le_sub_one_of_pos
      (show 0 < 1+30*loss v by positivity)]
  unfold disclosed
  linarith only [mul_le_mul_of_nonneg_left (partial_pair_price v)
    (show 0 ≤ 1-θ by linarith),mul_le_mul_of_nonneg_left full low]

theorem partial_archive (v : J → FourLaw X) (w : J → ℝ) {n R K θ : ℝ}
    (low : 0 ≤ θ) (high : θ ≤ 1)
    (nn : ∀ i, 0 ≤ w i) (count : ∑ i, w i=n)
    (chain : ∑ i, w i*disclosed (v i) θ ≤ R)
    (budget : ∑ i, w i*loss (v i) ≤ K) :
    n*((4+θ)*log 2)-(5+25*θ)*K ≤ R := by
  have h := sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (partial_price (v i) low high) (nn i))
  simp only [mul_sub,mul_left_comm (w _) (5+25*θ),sum_sub_distrib,← sum_mul,
    ← mul_sum,count] at h
  linarith only [h,chain,mul_le_mul_of_nonneg_left budget (by positivity : 0 ≤ 5+25*θ)]

end
end Recall
