import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic

/-! Exact public alphabet test. d is the required squared cosine.
All probabilities in the table are over the device's own write. -/
namespace Relations
noncomputable section
variable {p q a s z d e L U : ℝ}

def binaryLeft (d : ℝ) := 6*d/(1+2*d)
def binaryCost (s : ℝ) := 6*((s-1)*(2-s))/(s*(3-s))

def binaryChannel (z d e p q a : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ a ∧ a ≤ 1 ∧
  z ≤ q-p-a ∧
  2*d*(p+q+a)*(3-(p+q+a)) ≤ (3*p-(p+q+a))^2 ∧
  6*(p*(1-p)+q*(1-q)+a*(1-a)) ≤ e*(p+q+a)*(3-(p+q+a))

theorem variance_word (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (a0 : 0 ≤ a) (a1 : a ≤ 1) :
    (p+q+a-1)*(2-(p+q+a)) ≤ p*(1-p)+q*(1-q)+a*(1-a) := by
  linarith only [mul_nonneg (mul_nonneg p0 q0) a0,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr p1) (sub_nonneg.mpr q1)) (sub_nonneg.mpr a1)]

theorem binary_bounds (hz : 0<z) (hd : 1/4<d) (h : binaryChannel z d e p q a) :
    binaryLeft d ≤ p+q+a ∧ p+q+a ≤ 2-z ∧ binaryCost (p+q+a) ≤ e := by
  obtain ⟨p0,p1,q0,q1,a0,a1,hb,ang,repl⟩ := h
  have hs : 0<p+q+a := by linarith
  have hm : p+q+a ≤ 2-z := by linarith
  have upper : (3*p-(p+q+a))^2 ≤ (p+q+a)^2 := by
    linarith only [mul_nonneg p0 (show 0 ≤ 2*(p+q+a)-3*p by linarith)]
  refine ⟨?_,hm,?_⟩
  · rw [binaryLeft,div_le_iff₀ (by linarith : 0<1+2*d)]
    apply le_of_mul_le_mul_left _ hs
    linarith only [ang,upper]
  · rw [binaryCost,div_le_iff₀ (mul_pos hs (show 0<3-(p+q+a) by linarith))]
    linarith only [repl,variance_word p0 p1 q0 q1 a0 a1]

theorem binary_entry (hd : 1/4<d) : 1<binaryLeft d := by
  rw [binaryLeft,lt_div_iff₀ (by linarith : 0<1+2*d)]
  linarith

theorem binary_realized (hz : 0<z) (hd : 1/4<d) (hl : binaryLeft d ≤ s)
    (hu : s ≤ 2-z) (he : binaryCost s ≤ e) :
    binaryChannel z d e 0 1 (s-1) := by
  have hs := lt_of_lt_of_le (binary_entry hd) hl
  rw [binaryCost,div_le_iff₀ (mul_pos (show 0<s by linarith) (show 0<3-s by linarith))] at he
  rw [binaryLeft,div_le_iff₀ (by linarith : 0<1+2*d)] at hl
  refine ⟨le_rfl,zero_le_one,zero_le_one,le_rfl,by linarith,by linarith,by linarith,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hl (show 0≤s by linarith)]
  · linarith only [he]

theorem compare_binary_cost (hL : 1≤L) (hL' : L≤2) (hs : 1≤s) (hs' : s≤2)
    (h : (L-1)*(2-L) ≤ (s-1)*(2-s)) : binaryCost L ≤ binaryCost s := by
  rw [binaryCost,binaryCost,div_le_div_iff₀
    (mul_pos (by linarith : 0<L) (by linarith : 0<3-L))
    (mul_pos (by linarith : 0<s) (by linarith : 0<3-s))]
  linarith only [h]

theorem binary_two_ends (hL : 1≤L) (hU : U≤2) (a : L≤s) (b : s≤U) :
    min (binaryCost L) (binaryCost U) ≤ binaryCost s := by
  rcases le_total s (3/2) with low|high
  · refine (min_le_left _ _).trans (compare_binary_cost hL (by linarith)
      (by linarith) (by linarith) ?_)
    linarith only [mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ 3-s-L by linarith)]
  · refine (min_le_right _ _).trans (compare_binary_cost (by linarith) hU
      (by linarith) (by linarith) ?_)
    linarith only [mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ s+U-3 by linarith)]

theorem two_symbol_frontier (hz : 0<z) (hd : 1/4<d) :
    (∃ p q a, binaryChannel z d e p q a) ↔
     binaryLeft d ≤ 2-z ∧ min (binaryCost (binaryLeft d)) (binaryCost (2-z)) ≤ e := by
  constructor
  · rintro ⟨p,q,a,h⟩
    obtain ⟨a,b,c⟩ := binary_bounds hz hd h
    exact ⟨a.trans b,(binary_two_ends (binary_entry hd).le (by linarith) a b).trans c⟩
  · rintro ⟨ok,win⟩
    rcases min_le_iff.mp win with l|u
    · exact ⟨_,_,_,binary_realized hz hd le_rfl ok l⟩
    · exact ⟨_,_,_,binary_realized hz hd ok le_rfl u⟩

theorem binary_prefers_reversal (hs : 1≤s) (hu : s≤2) (hp : 0<p) (hq : 0<q) :
    let same := p*(s/(2*(3-s)))
    let cross := q*((3*(s-1)^2-s^2)/(s*(3-s)))
    same+cross < same-cross ∧ (same+cross)^2 < (same-cross)^2 := by
  have e : 3*(s-1)^2-s^2<0 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)]
  have w : 0<s := by linarith
  have b : 0<3-s := by linarith
  have m := mul_pos hp (div_pos w (mul_pos (show (0:ℝ)<2 by norm_num) b))
  have n := mul_neg_of_pos_of_neg hq (div_neg_of_neg_of_pos e (mul_pos w b))
  dsimp
  exact ⟨by linarith only [n],by linarith only [mul_neg_of_pos_of_neg m n]⟩

end
end Relations
