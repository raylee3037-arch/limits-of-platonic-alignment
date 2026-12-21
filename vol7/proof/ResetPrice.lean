import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exposed lower envelope for the joint reset and conditional
entropy problem. u,v,w are the conditional variances of the two signs
and their product. r,s are marginal reset probabilities. No constraint
on the private alphabet is used in this price bound. -/
namespace Suspension
noncomputable section

structure Shade (r s u v w h a b : ℝ) : Prop where
  r0 : 0 ≤ r
  s0 : 0 ≤ s
  r1 : r ≤ 1
  s1 : s ≤ 1
  h0 : 0 ≤ h
  fu : u ≤ h
  fv : v ≤ h
  total : u+v+w ≤ 2*h
  first : a-r ≤ (1-r)*u
  second : a-s ≤ (1-s)*v
  third : b-r-s ≤ (1-r-s)*w

variable {r s u v w h a b x : ℝ}

theorem single_shade (m : Shade r s u v w h a b) :
    2*a-(r+s) ≤ (2-(r+s))*h := by
  linarith [m.first,m.second,mul_nonneg (sub_nonneg.mpr m.r1) (sub_nonneg.mpr m.fu),
    mul_nonneg (sub_nonneg.mpr m.s1) (sub_nonneg.mpr m.fv)]

theorem joint_shade (m : Shade r s u v w h a b) (size : r+s ≤ 1) :
    2*a+b-2*(r+s) ≤ (2-(r+s))*h := by
  have k : 0 ≤ 1-r-s := by linarith
  linarith [m.first,m.second,m.third,mul_nonneg k (sub_nonneg.mpr m.total),
    mul_nonneg m.s0 (sub_nonneg.mpr m.fu),mul_nonneg m.r0 (sub_nonneg.mpr m.fv)]

theorem first_line (x0 : 0 ≤ x) (x1 : x ≤ 1/3)
    (test : 4/3-2*x ≤ (2-x)*h) : 2/3-4*x/5 ≤ h := by
  have pos : 0 < 2-x := by linarith
  apply le_of_mul_le_mul_left _ pos
  linarith [mul_nonneg x0 (sub_nonneg.mpr x1)]

theorem second_line (x0 : 1/3 ≤ x) (x1 : x ≤ 1)
    (test : 1-x ≤ (2-x)*h) : 3/5*(1-x) ≤ h := by
  have pos : 0 < 2-x := by linarith
  apply le_of_mul_le_mul_left _ pos
  linarith [mul_nonneg (sub_nonneg.mpr x0) (sub_nonneg.mpr x1)]

def resetBill (c : ℝ) : ℝ := min (2/3) (min (2/5+c/3) c)

theorem joint_reset_price (m : Shade r s u v w h (1/2) (1/3)) {c : ℝ} (cp : 0 ≤ c) :
    resetBill c ≤ h+c*(r+s) := by
  have A : resetBill c ≤ 2/3 := min_le_left _ _
  have B : resetBill c ≤ 2/5+c/3 := (min_le_right _ _).trans (min_le_left _ _)
  have C : resetBill c ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  have x0 := add_nonneg m.r0 m.s0
  rcases le_total (r+s) (1/3) with xl|xl
  · have test := joint_shade m (by linarith)
    have line := first_line x0 xl (h:=h) (by linarith)
    linarith [mul_nonneg (sub_nonneg.mpr xl) (sub_nonneg.mpr A),
      mul_nonneg x0 (sub_nonneg.mpr B)]
  rcases le_total (r+s) 1 with xh|xh
  · have test := single_shade m
    have line := second_line xl xh (h:=h) (by linarith)
    linarith [mul_nonneg (sub_nonneg.mpr xh) (sub_nonneg.mpr B),
      mul_nonneg (sub_nonneg.mpr xl) (sub_nonneg.mpr C)]
  linarith [m.h0,mul_nonneg cp (sub_nonneg.mpr xh)]

theorem inner_tariff (m : Shade r s u v w h (1/2) (1/3)) {c : ℝ}
    (lo : 3/5 < c) (hi : c < 4/5)
    (tight : h+c*(r+s) ≤ 2/5+c/3) : r+s = 1/3 ∧ h = 2/5 := by
  have xl : 1/3 ≤ r+s := by
    by_contra! t
    have test := joint_shade m (by linarith)
    have line := first_line (add_nonneg m.r0 m.s0) t.le (h:=h) (by linarith)
    linarith [mul_pos (sub_pos.mpr hi) (sub_pos.mpr t)]
  have xh : r+s ≤ 1 := by
    by_contra! t
    linarith [m.h0,mul_pos (show 0<c by linarith) (sub_pos.mpr t)]
  have line := second_line xl xh (h:=h) (by linarith [single_shade m])
  have eq : r+s=1/3 := by
    apply le_antisymm _ xl
    by_contra! t
    linarith [mul_pos (sub_pos.mpr lo) (sub_pos.mpr t)]
  rw [eq] at tight
  constructor
  · exact eq
  · linarith

theorem equal_tariff (m : Shade r s u v w h (1/2) (1/3))
    (wn : 0 ≤ w) (x0 : r+s=1/3) (cost : h=2/5) :
    r=1/6 ∧ s=1/6 ∧ u=2/5 ∧ v=2/5 ∧ w=0 := by
  have i := m.first.trans (mul_le_mul_of_nonneg_left m.fu (sub_nonneg.mpr m.r1))
  have j := m.second.trans (mul_le_mul_of_nonneg_left m.fv (sub_nonneg.mpr m.s1))
  rw [cost] at i j
  have hr : r=1/6 := by linarith
  have hs : s=1/6 := by linarith
  have k := m.first
  have l := m.second
  rw [hr] at k
  rw [hs] at l
  exact ⟨hr,hs,by linarith [m.total],by linarith [m.total],by linarith [m.total]⟩

theorem three_tariffs :
    Shade 0 0 (1/2) (1/2) (1/3) (2/3) (1/2) (1/3) ∧
    Shade (1/6) (1/6) (2/5) (2/5) 0 (2/5) (1/2) (1/3) ∧
    Shade (1/2) (1/2) 0 0 0 0 (1/2) (1/3) := by
  refine ⟨?_,?_,?_⟩ <;> constructor <;> norm_num

end
end Suspension
