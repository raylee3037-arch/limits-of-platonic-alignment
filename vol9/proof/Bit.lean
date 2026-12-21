import Information
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A sharp entropy/variance comparison for an arbitrary finite private
alphabet. The logarithmic series is used only for the two-mass split. -/
namespace Recall
noncomputable section
open Real Finset

theorem symmetric_power {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (eq : x+y=1)
    (n : ℕ) : 2*(1/2:ℝ)^n ≤ x^n+y^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have t : 0 ≤ (x-y)*(x^n-y^n) := by
      rcases le_total x y with h|h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h)
          (sub_nonpos.2 (pow_le_pow_left₀ hx h n))
      · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (pow_le_pow_left₀ hy h n))
    rw [pow_succ,pow_succ,pow_succ]
    nlinarith only [ih,t,congrArg (fun a => a*(x^n+y^n)) eq]

theorem two_mass {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (eq : x+y=1) :
    4*log 2*x*y ≤ -(x*log x+y*log y) := by
  have a := hasSum_pow_div_log_of_abs_lt_one
    (show |x| < 1 by rw [abs_of_pos hx]; linarith)
  have b := hasSum_pow_div_log_of_abs_lt_one
    (show |y| < 1 by rw [abs_of_pos hy]; linarith)
  have c := hasSum_pow_div_log_of_abs_lt_one (show |(1/2:ℝ)|<1 by norm_num)
  have g : 4*x*y*(-log (1-1/2)) ≤ y*(-log (1-x))+x*(-log (1-y)) := by
    refine hasSum_le (fun n => ?_) (c.mul_left (4*x*y)) ((a.mul_left y).add (b.mul_left x))
    simp only [pow_succ,← mul_div_assoc,← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left
      (symmetric_power hx.le hy.le eq n) (mul_pos hx hy).le]
  rw [show (1:ℝ)-1/2=2⁻¹ by norm_num,log_inv,show 1-x=y by linarith,
    show 1-y=x by linarith] at g
  linarith only [g]

theorem merge_bit {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (le : x+y ≤ 1) :
    4*log 2*x*y ≤ (x+y)*log (x+y)-x*log x-y*log y := by
  rcases hx.eq_or_lt with e|a
  · subst x; simp
  rcases hy.eq_or_lt with e|b
  · subst y; simp
  have h := add_pos a b
  have g := two_mass (div_pos a h) (div_pos b h) (by rw [← add_div,div_self h.ne'])
  rw [log_div a.ne' h.ne',log_div b.ne' h.ne'] at g
  have k : 4*log 2*x*y ≤ ((x+y)*log (x+y)-x*log x-y*log y)*(x+y) := by
    field_simp at g
    linarith only [g]
  have z : 0 ≤ 4*log 2*x*y := by have := log_nonneg (show (1:ℝ) ≤ 2 by norm_num); positivity
  have d := nonneg_of_mul_nonneg_left (z.trans k) h
  exact k.trans (mul_le_of_le_one_right d le)

variable {I : Type}

theorem partial_entropy (s : Finset I) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (unit : ∑ i ∈ s, p i ≤ 1) :
    2*log 2*((∑ i ∈ s, p i)^2-∑ i ∈ s, (p i)^2) ≤
    (∑ i ∈ s, p i)*log (∑ i ∈ s, p i) - ∑ i ∈ s, p i*log (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi] at unit
    have e := ih (by linarith [hp i])
    have m := merge_bit (hp i) (sum_nonneg (s:=s) (fun j _ => hp j)) unit
    simp only [sum_insert hi]
    linarith only [m,e]

theorem collision_price [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (unit : ∑ i, p i = 1) :
    2*log 2*(1-coll p) ≤ ent p := by
  simpa only [unit,one_pow,log_one,mul_zero,zero_sub,ent,coll] using
    partial_entropy univ p hp unit.le

variable [Fintype I]
theorem private_variance (p r : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (unit : ∑ i, p i = 1) (bnd : ∀ i, |r i| ≤ 1) :
    log 2 * ((∑ i, p i*(r i)^2) - (∑ i, p i*r i)^2) ≤ ent p := by
  classical
  have step (i j : I) :
      p i*p j*(r i-r j)^2 ≤ 4*(p i*p j - if j=i then (p i)^2 else 0) := by
    by_cases h : j=i
    · subst j; simp [sq]
    simp only [h,ite_false,sub_zero]
    rw [mul_comm 4]
    have u := abs_le.mp (bnd i)
    have v := abs_le.mp (bnd j)
    exact mul_le_mul_of_nonneg_left (by nlinarith [u.1,u.2,v.1,v.2]) (mul_nonneg (hp i) (hp j))
  have h := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => step i j))
  have e (i j : I) : p i*p j*(r i-r j)^2 =
      (p i*(r i)^2)*p j + p i*(p j*(r j)^2) - (2*(p i*r i))*(p j*r j) := by ring
  simp only [e,← mul_sum,sum_sub_distrib,sum_add_distrib,← sum_mul,unit,
    sum_ite_eq',mem_univ,ite_true,mul_one,one_mul] at h
  have g : (∑ i, p i*(r i)^2) - (∑ i, p i*r i)^2 ≤ 2*(1-coll p) := by
    unfold coll; linarith only [h]
  have z := mul_le_mul_of_nonneg_left g (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
  linarith only [z,collision_price p hp unit]

end
end Recall
