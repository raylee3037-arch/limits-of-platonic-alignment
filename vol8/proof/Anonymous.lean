import Cue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Continuity

/-! Global whitening. The two-state construction is an equilateral
three-symbol experiment. This verifies the scalar score of every whitening,
the sharp nuisance interval, its endpoint tests and the sign switch. -/
namespace Relations
noncomputable section
open Set

def anonTarget (b : ℝ) := 1-b-b/2
def otherScore (b t : ℝ) := (1-b)*(1-t)^2/4-b*t^2/2

-- With output values (2x,-x+y,-x-y), the population mass is uniform.
def sampleBlind (b t x y : ℝ) :=
  (1-b)*((2*x)^2/3+((-x+(1-t)*y/2)^2+(-x-(1-t)*y/2)^2)/3) +
  b*((2*x)*(-x+y)+(2*x)*(-x-y)+(-x+t*y)*(-x-t*y))/3

theorem blind_diagonal (b t x y : ℝ) :
    sampleBlind b t x y = anonTarget b*(2*x^2)+otherScore b t*(2*y^2/3) := by
  unfold sampleBlind anonTarget otherScore
  ring

theorem blind_normal (x y : ℝ) :
    ((2*x)^2+(-x+y)^2+(-x-y)^2)/3 = 2*x^2+2*y^2/3 := by ring

theorem blind_raw_strict (b t x y : ℝ)
    (h : otherScore b t < anonTarget b) (hy : y ≠ 0)
    (hw : 2*x^2+2*y^2/3=1) : sampleBlind b t x y < anonTarget b := by
  rw [blind_diagonal]
  have a:= mul_lt_mul_of_pos_right h (show 0 < 2*y^2/3 by positivity)
  linarith [congrArg (fun z => anonTarget b*z) hw]

theorem blind_rich_strict (b t x y : ℝ)
    (h : |otherScore b t| < |anonTarget b|) (hy : y ≠ 0)
    (hw : 2*x^2+2*y^2/3=1) :
    (anonTarget b)^2*(2*x^2)+(otherScore b t)^2*(2*y^2/3) < (anonTarget b)^2 := by
  have h' := sq_lt_sq.mpr h
  have a:= mul_lt_mul_of_pos_right h' (show 0 < 2*y^2/3 by positivity)
  linarith [congrArg (fun z => (anonTarget b)^2*z) hw]

theorem nuisance_floor {b t m : ℝ} (hb : 0≤b) (hu : b≤1)
    (hm : |m|≤t) (ht : t≤1) : otherScore b t ≤ otherScore b m := by
  have a : (1-t)^2≤(1-m)^2 := by
    nlinarith [le_trans (le_abs_self m) hm]
  have c : m^2≤t^2 := sq_le_sq.mpr (hm.trans (le_abs_self t))
  unfold otherScore
  linarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hu),mul_le_mul_of_nonneg_left c hb]

theorem anonymous_signed {b t : ℝ} (hb : 0≤b) (hu : b≤1)
    (h0 : 0≤t) (ht : t≤1) :
    (∃ m, |m|≤t ∧ otherScore b m < anonTarget b) ↔ otherScore b t < anonTarget b := by
  constructor
  · rintro ⟨m,hm,hd⟩
    exact (nuisance_floor hb hu hm ht).trans_lt hd
  · exact fun h => ⟨t,(abs_of_nonneg h0).le,h⟩

theorem anonymous_absolute {b t : ℝ} (hb : 0≤b) (hu : b≤1)
    (h0 : 0≤t) (ht : t≤1) :
    (∃ m, |m|≤t ∧ |otherScore b m| < |anonTarget b|) ↔
      anonTarget b ≠ 0 ∧ otherScore b t < |anonTarget b| := by
  constructor
  · rintro ⟨m,hm,hd⟩
    exact ⟨abs_pos.mp ((abs_nonneg _).trans_lt hd),
      ((nuisance_floor hb hu hm ht).trans (le_abs_self _)).trans_lt hd⟩
  · rintro ⟨hn,hd⟩
    rcases le_total 0 (otherScore b t) with h|h
    · exact ⟨t,(abs_of_nonneg h0).le,by rwa [abs_of_nonneg h]⟩
    · have cont : Continuous (otherScore b) := by unfold otherScore; continuity
      have left : 0 ≤ otherScore b 0 := by unfold otherScore; linarith
      obtain ⟨u,hU,r⟩ := intermediate_value_Icc' h0 cont.continuousOn
        (show 0∈Icc (otherScore b t) (otherScore b 0) from ⟨h,left⟩)
      exact ⟨u,by rw [abs_of_nonneg hU.1];exact hU.2,by rw [r,abs_zero];exact abs_pos.mpr hn⟩

theorem no_extra_signed (b : ℝ) : otherScore b 0 < anonTarget b ↔ b<3/5 := by
  unfold otherScore anonTarget
  constructor <;> intro h <;> linarith

theorem no_extra_square (b : ℝ) (hu : b≤1) :
    |otherScore b 0| < |anonTarget b| ↔ b<3/5 ∨ 5/7<b := by
  have w : 0 ≤ otherScore b 0 := by unfold otherScore;linarith
  rw [abs_of_nonneg w,lt_abs]
  unfold otherScore anonTarget
  constructor
  · rintro (h|h)
    · left;linarith
    · right;linarith
  · rintro (h|h)
    · left;linarith
    · right;linarith

theorem explicit_label_square (b : ℝ) (hb : 0<b) :
    |1-b-b| < 1-b+b/2 ↔ b<4/5 := by
  rw [abs_lt]
  constructor
  · intro h;linarith [h.1]
  · intro h;constructor <;> linarith

end
end Relations
