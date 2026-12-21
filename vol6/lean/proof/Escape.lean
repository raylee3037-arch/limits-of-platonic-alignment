import Four
import Mathlib.Tactic.FieldSimp
/-! The two-feature head and the open low-sublevel chart.
Training.lean and OpenTraining.lean certify the adaptive discrete path. -/
namespace Stable
noncomputable section

def oneSide (q l x : ℝ) : ℝ :=
  q * (max x 0 - max (x-1/2) 0 - (max (x-1/2) 0 - max (x-19/20) 0) * (10/9)) +
  l * (max (x-1/2) 0 - max (x-19/20) 0) * (20/9)
def twoHead (q l x : ℝ) : ℝ := oneSide q l x - oneSide q l (-x)

theorem side_zero (q l x : ℝ) (hx : x ≤ 0) : oneSide q l x = 0 := by
  unfold oneSide
  rw [max_eq_right hx,max_eq_right (show x-1/2 ≤ 0 by linarith),
      max_eq_right (show x-19/20 ≤ 0 by linarith)]
  ring

theorem middle_head (q l x : ℝ) (hx : |x| ≤ 1/2) : twoHead q l x = q*x := by
  obtain ⟨lb,ub⟩ := abs_le.mp hx
  unfold twoHead oneSide
  rw [max_eq_right (show x-1/2 ≤ 0 by linarith),
      max_eq_right (show x-19/20 ≤ 0 by linarith),
      max_eq_right (show -x-1/2 ≤ 0 by linarith),
      max_eq_right (show -x-19/20 ≤ 0 by linarith)]
  rcases le_total x 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    ring
  rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  ring

theorem right_head (q l x : ℝ) (hx : 19/20 ≤ x) : twoHead q l x = l := by
  rw [twoHead,side_zero q l (-x) (by linarith),oneSide]
  rw [max_eq_left (show 0 ≤ x by linarith),max_eq_left (show 0 ≤ x-1/2 by linarith),
      max_eq_left (show 0 ≤ x-19/20 by linarith)]
  ring

theorem left_head (q l x : ℝ) (hx : x ≤ -(19/20)) : twoHead q l x = -l := by
  have h := right_head q l (-x) (by linarith)
  rw [twoHead,neg_neg] at h
  unfold twoHead
  linarith

def chart (a b c q l : ℝ) :=
  c^2+(q*c-b)^2+((q-1)^2+1)*a^2/2+l^2/2
def network4 (a b c t q l : ℝ) :=
  excess4 a b c t (twoHead q l (a+t*c)) (twoHead q l (a-t*c))
    (twoHead q l (-a+t*b)) (twoHead q l (-a-t*b))

theorem chart_formula {a b c t : ℝ} (q l : ℝ) (ht : t^2 = 2)
    (p : |a+t*c| ≤ 1/2) (m : |a-t*c| ≤ 1/2)
    (pos : 19/20 ≤ -a+t*b) (neg : -a-t*b ≤ -(19/20)) :
    network4 a b c t q l = chart a b c q l := by
  rw [network4,middle_head _ _ _ p,middle_head _ _ _ m,
      right_head _ _ _ pos,left_head _ _ _ neg,excess4,chart]
  linear_combination (q*c-b)^2/2*ht

theorem exact_zero (t : ℝ) : network4 1 0 0 t 0 1 = 0 := by
  simp only [network4,mul_zero,add_zero,sub_zero,right_head 0 1 1 (by norm_num),
    left_head 0 1 (-1) (by norm_num),excess4]
  ring

theorem exact_head {a b c t q l : ℝ} (ht : t^2 = 2) (f : frame a b c)
    (h : network4 a b c t q l = 0) : D a = 0 := by
  unfold network4 at h
  exact exact_collision f ht (by intro hc;rw [hc,mul_zero,add_zero,sub_zero]) h

theorem escape_near {t : ℝ} (ht : t^2 = 2) (tp : 0 < t) {δ : ℝ} (pd : 0 < δ) :
    ∃ a b c q l : ℝ, frame a b c ∧ b ≥ 0 ∧ network4 a b c t q l < δ ∧ D a = 2 := by
  obtain ⟨c,cp,ch⟩ := exists_between (lt_min pd (show (0:ℝ) < 1/8 by norm_num))
  obtain ⟨cd,cs⟩ := lt_min_iff.mp ch
  let b := Real.sqrt (1-c^2)
  have bp : 0 ≤ b := Real.sqrt_nonneg _
  have be : b^2 = 1-c^2 := Real.sq_sqrt (by nlinarith)
  have b9 : 9/10 ≤ b := by nlinarith
  have t1 : 7/5 ≤ t := by nlinarith
  have t2 : t ≤ 3/2 := by nlinarith
  have p : |0+t*c| ≤ 1/2 := by rw [abs_le];constructor <;> nlinarith
  have m : |0-t*c| ≤ 1/2 := by rw [abs_le];constructor <;> nlinarith
  have pos : 19/20 ≤ -0+t*b := by nlinarith
  have neg : -0-t*b ≤ -(19/20) := by nlinarith
  refine ⟨0,b,c,b/c,0,by unfold frame;nlinarith,bp,?_,by simp [D]⟩
  rw [chart_formula _ _ ht p m pos neg,chart,div_mul_cancel₀ _ cp.ne']
  nlinarith

def inside (a b c q l : ℝ) :=
  frame a b c ∧ 0 ≤ b ∧ 3 < q ∧ chart a b c q l < 1/25

theorem barrier {a b c q l : ℝ} (h : inside a b c q l) :
    97/100 < b ∧ 77/100 < q*c ∧ 0 < c ∧ c < 1/5 ∧ 77/20 < q := by
  obtain ⟨f,bp,qp,k⟩ := h
  unfold frame at f
  unfold chart at k
  have aux : 5 ≤ (q-1)^2+1 := by nlinarith
  have low := mul_le_mul_of_nonneg_right aux (sq_nonneg a)
  have c1 : c^2 < 1/25 := by
    nlinarith only [k,low,sq_nonneg a,sq_nonneg (q*c-b),sq_nonneg l]
  have a1 : a^2 < 2/125 := by
    nlinarith only [k,low,sq_nonneg c,sq_nonneg (q*c-b),sq_nonneg l]
  have r1 : (q*c-b)^2 < 1/25 := by
    nlinarith only [k,low,sq_nonneg a,sq_nonneg c,sq_nonneg l]
  have b1 : 97/100 < b := by nlinarith only [f,bp,c1,a1]
  have r2 : 77/100 < q*c := by nlinarith only [r1,b1,sq_nonneg (q*c-b+1/5)]
  have cp : 0 < c := pos_of_mul_pos_right (by linarith only [r2] : 0 < q*c) (by linarith)
  have c2 : c < 1/5 := by nlinarith
  refine ⟨b1,r2,cp,c2,?_⟩
  nlinarith only [r2,c2,qp]

theorem no_stationary {a b c q l : ℝ} (h : inside a b c q l)
    (da : a*(b*((q-1)^2+1)+2*(q*c-b)) = 0)
    (dq : 2*c*(q*c-b)+(q-1)*a^2 = 0) :
    2*b*c+2*(q*c-b)*(b*q+c) ≠ 0 := by
  obtain ⟨bp,r,cp,_,qp⟩ := barrier h
  have po : 0 < b*((q-1)^2+1)+2*(q*c-b) := by
    nlinarith [mul_pos (show 0 < b by linarith)
      (show 0 < (q-1)^2-1 by nlinarith)]
  have aa := (mul_eq_zero.mp da).resolve_right po.ne'
  rw [aa] at dq
  have he : q*c-b=0 := by
    have hu : 2*c*(q*c-b)=0 := by simpa using dq
    exact (mul_eq_zero.mp hu).resolve_left (by positivity)
  rw [he]
  have b0 : 0 < b := by linarith
  simpa only [mul_zero,zero_mul,add_zero] using (show 2*b*c ≠ 0 by positivity)

end
end Stable
