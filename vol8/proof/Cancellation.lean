import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An energy derivative of zero can be misleading. This file checks the
opposite-sign comparison, including unequal local residual lengths.
Notation: t is the *square* of a column norm. -/
namespace Relations
noncomputable section
variable {p q a l h t u w z : ℝ}

theorem opposite_coordinates (p q l h : ℝ) :
    ((l*p-h*q)^2+(l*q-h*p)^2)/2 =
      (l-h)^2*((p+q)/2)^2+(l+h)^2*((p-q)/2)^2 ∧
    (p^2+q^2)/2=((p+q)/2)^2+((p-q)/2)^2 := by
  constructor <;> ring

theorem small_derivative (ha : 0<a) (aa : a≤1) (al : a≤l)
    (ht : 0<t) (tt : t≤1) (hw : t≤2*w^2)
    (v : (l-h)^2*w^2+(l+h)^2*z^2 ≤ a^4*t^3/1024) :
    l-h ≤ a*t/16 ∧ z^2 ≤ a*t/1024 := by
  have f : a^2≤1 := by nlinarith
  have b : a^4≤a^2 := by nlinarith only [f,sq_nonneg a]
  have c : (l-h)^2≤a^2*t^2/512 := by
    apply le_of_mul_le_mul_right _ ht
    linarith only [v,mul_nonneg (sq_nonneg (l+h)) (sq_nonneg z),
      mul_le_mul_of_nonneg_left hw (sq_nonneg (l-h)),
      mul_le_mul_of_nonneg_right b (show 0≤t^3 by positivity)]
  have k : l-h≤a*t/16 := by
    by_contra! e
    nlinarith only [c,mul_pos (sub_pos.mpr e) (show 0<l-h+a*t/16 by
      linarith only [e,mul_pos ha ht])]
  have ah : a≤l+h := by
    linarith only [ha,k,al,mul_le_mul_of_nonneg_left tt ha.le]
  have ac : a^4≤a^3 := by
    linarith only [mul_le_mul_of_nonneg_left aa (show 0≤a^3 by positivity)]
  have tc : t^3≤t := by
    have m : t^2≤1 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left m ht.le]
  have ab : a^4*t^3≤a^3*t :=
    mul_le_mul ac tc (by positivity) (by positivity)
  refine ⟨k,?_⟩
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
  have h2 : a^2≤(l+h)^2 := by nlinarith only [ah,ha]
  linarith only [v,mul_nonneg (sq_nonneg (l-h)) (sq_nonneg w),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg z),ab]

theorem opposite_gap (ha : 0<a) (al : a≤l) (ht : 0<t)
    (hu : l<u) (cap : u+l≤3) (root : u^2=l^2+(1+a/8)*t)
    (wz : w^2+z^2=t) (k : l-h≤a*t/16) (sz : z^2≤a*t/1024) :
    (u-2*a+l)*(u-h)<w^2 := by
  have lo : t≤3*(u-l) := by
    linarith only [root,mul_pos ha ht,
      mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr hu.le)]
  have pos : 0≤u-2*a+l := by linarith
  have b : u-2*a+l≤3 := by linarith
  have e := mul_le_mul_of_nonneg_left k pos
  linarith only [root,wz,sz,e,mul_pos ha ht,
    mul_le_mul_of_nonneg_right b (mul_pos ha ht).le,
    mul_le_mul_of_nonneg_left lo ha.le]

theorem reversed_comparison (ha : 0<a) (aa : a≤1) (al : a≤l)
    (ht : 0<t) (tt : t≤1) (hw : t≤2*w^2) (wz : w^2+z^2=t)
    (hu : l<u) (cap : u+l≤3) (root : u^2=l^2+(1+a/8)*t)
    (v : (l-h)^2*w^2+(l+h)^2*z^2 ≤ a^4*t^3/1024) :
    ∃ i j : ℝ, 0<i^2+j^2 ∧
      u*(i^2+j^2)<(2*a-l)*i^2-2*w*i*j+h*j^2 := by
  obtain ⟨d,f⟩ := small_derivative ha aa al ht tt hw v
  have g := opposite_gap ha al ht hu cap root wz d f
  have e : 0<u-2*a+l := by linarith
  refine ⟨-w,u-2*a+l,by positivity,?_⟩
  linarith only [mul_lt_mul_of_pos_right g e]

theorem pressure_bound {x r c η : ℝ} (hx : 0≤x) (hr : 0≤r) (hu : c*x^2 ≤ 4*x*r+r^2+η) (u : ℝ) (g : 0≤u) (e : u^2=4+c)
    (he : η=0) : (u-2)*x≤r := by
  have w : 0<2*x+r ∨ x=0 := by
    rcases hx.eq_or_lt with a|a
    · exact Or.inr a.symm
    · left;linarith
  rcases w with a|a
  · by_contra! f
    have b : 0<u*x+(2*x+r) := by linarith only [a,mul_nonneg g hx]
    linarith only [hu,he,mul_pos (sub_pos.mpr (show 2*x+r<u*x by linarith only [f])) b,
      congrArg (fun d => d*x^2) e]
  · subst x;simpa using hr

end
end Relations
