import Exposure
import Mathlib.Tactic.FieldSimp

/-! The phase and three-state schedule have different prices.
Subspace comparisons for restricted mixing, at rho = 3/8. -/
namespace Suspension
noncomputable section

def clockA (k : ℝ) := (1+2*k)/3
def clockB (k : ℝ) := (1-k)/3
def clockC (k : ℝ) := (2+k)/6
def wanted (k : ℝ) := 8*k/3

theorem clock_no_mix (k : ℝ) : clockA k + clockB k < wanted k ↔ 2/7<k := by
  unfold clockA clockB wanted
  constructor <;> intro h <;> linarith

theorem clock_fair (k : ℝ) : 1/2 < wanted k ↔ 3/16<k := by
  unfold wanted
  constructor <;> intro h <;> linarith

theorem clock_one_mix {k : ℝ} (pos : 0<k) :
    clockA k < wanted k ∧
    (wanted k-clockA k)*(wanted k-clockA k/2)>clockB k^2/2 ↔ 18/83<k := by
  have eq : (wanted k-clockA k)*(wanted k-clockA k/2)-clockB k^2/2=k*(83*k-18)/18 := by
    unfold wanted clockA clockB
    ring
  constructor
  · rintro ⟨_,h⟩
    apply lt_of_mul_lt_mul_left _ pos.le
    linarith only [h,eq]
  intro h
  constructor
  · unfold wanted clockA
    linarith
  linarith only [eq,mul_pos pos (show 0<83*k-18 by linarith)]

theorem clock_two_mix {k : ℝ} (pos : 0<k) :
    clockA k < wanted k ∧
      0<2*clockC k*(wanted k-clockC k)*(wanted k-clockA k)
          +(wanted k-2*clockC k)*clockB k^2 ↔ 0<104*k^2+121*k-30 := by
  have eq : 2*clockC k*(wanted k-clockC k)*(wanted k-clockA k)
          +(wanted k-2*clockC k)*clockB k^2=k*(104*k^2+121*k-30)/54 := by
    unfold wanted clockA clockB clockC
    ring
  constructor
  · rintro ⟨_,h⟩
    apply lt_of_mul_lt_mul_left _ pos.le
    linarith only [h,eq]
  intro h
  constructor
  · unfold wanted clockA
    by_contra! low
    linarith only [h,low,mul_le_mul_of_nonneg_left low pos.le]
  linarith only [eq,mul_pos pos h]

theorem clock_variation {c b r y t : ℝ} (hr : 0<r) (hc : 0<c)
    (pass : r*(y-c*(1+t^2)) > b^2*(1-t)^2/2) :
    0<2*c*(y-c)*r+(y-2*c)*b^2 := by
  have g : 0<2*c*r+b^2 := by positivity
  have u := mul_pos g (sub_pos.mpr pass)
  apply lt_of_mul_lt_mul_left _ hr.le
  linarith only [u,sq_nonneg ((2*c*r+b^2)*t-b^2)]

theorem expose_choice {c b r y : ℝ} (hr : 0<r) (hc : 0<c)
    (pass : 0<2*c*(y-c)*r+(y-2*c)*b^2) :
    ∃ x : ℝ, 0<x ∧ x≤1/2 ∧ y>2*c*(1-x) ∧ r*(y-2*c*x)>2*b^2*x := by
  let d := 2*c*r+b^2
  have hd : 0<d := by unfold d; positivity
  refine ⟨c*r/d, by positivity, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hd]
    unfold d
    nlinarith [sq_nonneg b]
  · apply lt_of_mul_lt_mul_right _ hd.le
    have e : (c*r/d)*d=c*r := div_mul_cancel₀ _ hd.ne'
    have k : 0< y*d-2*c*d+2*c*(c*r) := by
      unfold d
      linarith only [pass]
    linarith only [k, congrArg (fun m : ℝ => 2*c*m) e]
  apply lt_of_mul_lt_mul_right _ hd.le
  have e : (c*r/d)*d=c*r := div_mul_cancel₀ _ hd.ne'
  have k : 0< r*(y*d-2*c*(c*r))-2*b^2*(c*r) := by
    unfold d
    linarith only [mul_pos hr pass]
  linarith only [k,congrArg (fun m : ℝ => (2*b^2+2*c*r)*m) e]

theorem clock_singleton {K A Z : Type} (first second : K → A → Z)
    (access : ∀ k a b, first k a=second k b) (u : A) :
    ∃ g : K → Z, ∀ k a, first k a=g k ∧ second k a=g k := by
  exact ⟨fun k => second k u,fun k a => ⟨access k a u,
    (access k a a).symm.trans (access k a u)⟩⟩

end
end Suspension
