import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Strict single-crossing certificate for the independent Gaussian clips.
The supporting functional is strictly positive off the calibrated variance.
The proof uses strict convexity of the exponential and no numerical quadrature. -/
namespace Stable
noncomputable section
open Real Finset

def expQuot (d z : ℝ) := (exp (d*z) - 1) / z

theorem expQuot_strict {d x y : ℝ} (hd : d ≠ 0) (hx : 0 < x) (hy : x < y) :
    expQuot d x < expQuot d y := by
  have yp := hx.trans hy
  have sc {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : d*a < d*b) :
      (exp (d*a)-1)/(d*a) < (exp (d*b)-1)/(d*b) := by
    simpa using strictConvexOn_exp.secant_strict_mono
      (Set.mem_univ 0) (Set.mem_univ (d*a)) (Set.mem_univ (d*b))
      (mul_ne_zero hd ha.ne') (mul_ne_zero hd hb.ne') hab
  have u {a : ℝ} (ha : 0 < a) :
      expQuot d a = d*((exp (d*a)-1)/(d*a)) := by
    unfold expQuot
    field_simp
  rw [u hx,u yp]
  rcases lt_or_gt_of_ne hd with dn|dp
  · exact mul_lt_mul_of_neg_left (sc yp hx (mul_lt_mul_of_neg_left hy dn)) dn
  exact mul_lt_mul_of_pos_left (sc hx yp (mul_lt_mul_of_pos_left hy dp)) dp

def momentWeight (c q w z : ℝ) :=
  w*z*exp (-q*z)*(exp (-q*z)-c*exp (-z))

theorem weight_sign {q u w z : ℝ} (hq : q<1) (hw : 0<w) (hz : 0<z) :
    let a := momentWeight (exp ((1-q)*u)) q w z
    (z < u → a < 0) ∧ (u < z → 0 < a) := by
  dsimp only [momentWeight]
  rw [← Real.exp_add]
  have p : 0 < w*z*exp (-q*z) := by positivity
  constructor
  · intro v
    apply mul_neg_of_pos_of_neg p
    exact sub_neg.mpr (Real.exp_lt_exp.mpr (by nlinarith))
  intro v
  apply mul_pos p
  exact sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))

variable {I : Type} [Fintype I]

theorem weighted_crossing {a z : I → ℝ} (hz : ∀ i, 0 < z i)
    {u : ℝ} (hu : 0 < u) (hn : ∃ i, z i ≠ u)
    (sgn : ∀ i, (z i < u → a i < 0) ∧ (u < z i → 0 < a i))
    (h0 : ∑ i, a i = 0) {d : ℝ} (hd : d ≠ 0) :
    0 < ∑ i, a i * expQuot d (z i) := by
  have pos (i : I) (h : z i ≠ u) : 0 < a i*(expQuot d (z i) - expQuot d u) := by
    rcases lt_or_gt_of_ne h with v|v
    · exact mul_pos_of_neg_of_neg ((sgn i).1 v) (sub_neg.mpr (expQuot_strict hd (hz i) v))
    exact mul_pos ((sgn i).2 v) (sub_pos.mpr (expQuot_strict hd hu v))
  have e : 0 < ∑ i, a i*(expQuot d (z i)-expQuot d u) := by
    apply Finset.sum_pos'
    · intro i _
      by_cases h : z i = u
      · simp [h]
      exact (pos i h).le
    obtain ⟨i,hi⟩ := hn
    exact ⟨i,mem_univ _,pos i hi⟩
  simpa only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,h0,zero_mul,sub_zero] using e

def gaussianSupport (w z : I → ℝ) (c q v : ℝ) :=
  ∑ i, w i * (exp (-q*z i) - c*exp (-z i)) * (exp (-v*z i)-exp (-q*z i))

theorem gaussian_strict {w z : I → ℝ} (hw : ∀ i, 0 < w i) (hz : ∀ i, 0 < z i)
    (nz : ∃ i j, z i ≠ z j) {c q v : ℝ} (hc : 1 < c) (hq : q < 1)
    (h0 : ∑ i, momentWeight c q (w i) (z i) = 0) (h : v ≠ q) :
    0 < gaussianSupport w z c q v := by
  let u := Real.log c / (1-q)
  have hu : 0 < u := div_pos (Real.log_pos hc) (sub_pos.mpr hq)
  have he : exp ((1-q)*u) = c := by
    unfold u
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hq.ne'),Real.exp_log (by linarith)]
  have ne : ∃ i, z i ≠ u := by
    obtain ⟨i,j,hij⟩ := nz
    by_cases hi : z i = u
    · exact ⟨j,fun e => hij (hi.trans e.symm)⟩
    exact ⟨i,hi⟩
  have sg (i : I) := weight_sign (u := u) hq (hw i) (hz i)
  simp only [he] at sg
  have p := weighted_crossing hz hu ne sg h0 (sub_ne_zero.mpr h.symm)
  refine p.trans_eq ?_
  unfold gaussianSupport
  refine Finset.sum_congr rfl fun i _ => ?_
  have ex : exp (-v*z i) = exp (-q*z i)*exp ((q-v)*z i) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold momentWeight expQuot
  rw [ex]
  have hzi := hz i
  field_simp

variable {K : Type} [Fintype K] [Nonempty K]

def mixAt (v : K → ℝ) (z : ℝ) :=
  (∑ k, exp (-v k*z)) / (Fintype.card K : ℝ)

def mixGap (w z : I → ℝ) (c q : ℝ) (v : K → ℝ) :=
  ∑ i, w i * ((mixAt v (z i)-c*exp (-z i))^2 -
        (exp (-q*z i)-c*exp (-z i))^2)

theorem mix_split (w z : I → ℝ) (c q : ℝ) (v : K → ℝ) :
    mixGap w z c q v =
      (∑ i, w i*(mixAt v (z i)-exp (-q*z i))^2) +
      (2 / (Fintype.card K : ℝ)) * ∑ k, gaussianSupport w z c q (v k) := by
  have hp : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  unfold mixGap gaussianSupport
  rw [Finset.sum_comm (s := (Finset.univ : Finset K)), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
  unfold mixAt
  generalize (∑ k, exp (-v k*z i)) = s
  field_simp
  ring

theorem gaussian_mixture_strict {w z : I → ℝ} (hw : ∀ i, 0 < w i) (hz : ∀ i, 0 < z i)
    (nz : ∃ i j, z i ≠ z j) {c q : ℝ} (hc : 1 < c) (hq : q < 1)
    (h0 : ∑ i, momentWeight c q (w i) (z i) = 0) {v : K → ℝ}
    (diff : ∃ k, v k ≠ q) : 0 < mixGap w z c q v := by
  rw [mix_split]
  apply add_pos_of_nonneg_of_pos
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
  have hp : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  refine mul_pos (div_pos (by norm_num) hp) (Finset.sum_pos' ?_ ?_)
  · intro k _
    by_cases h : v k = q
    · simp [h,gaussianSupport]
    exact (gaussian_strict hw hz nz hc hq h0 h).le
  obtain ⟨k,hk⟩ := diff
  exact ⟨k,mem_univ _,gaussian_strict hw hz nz hc hq h0 hk⟩

end
end Stable
