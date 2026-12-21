import ResetEntropy
import Exposure

/-! An arbitrary posterior can be converted to an ordered-pair cover.
For binary words collect pairs by their difference. The simultaneous
loss of squared contrast is the cover weight on separating pairs. -/
namespace Suspension
open Real Finset
open scoped Classical
noncomputable section

variable {U R : Type} [Fintype U] [Fintype R]

omit [Fintype U] in
theorem merging_price (p : U → ℝ) (nn : ∀ x,0≤p x) (S : Finset U)
    (mass : ∑ x ∈ S,p x ≤ 1) :
    inkNats (∑ x ∈ S,p x)+2*((∑ x ∈ S,p x)^2-∑ x ∈ S,(p x)^2)*log 2 ≤
      ∑ x ∈ S,inkNats (p x) := by
  induction S using Finset.induction_on with
  | empty => simp [inkNats]
  | @insert x T hx ih =>
    rw [sum_insert hx] at mass
    have i := ih (by linarith [nn x])
    have j := split_ink (nn x) (sum_nonneg (s:=T) fun y _ => nn y) mass
    simp only [sum_insert hx]
    linarith

def maskCharge (p : U → ℝ) (x y : U) := if x=y then 0 else 2*p x*p y
def sepCharge (f : U → ℝ) (x y : U) := (1-f x*f y)/2

theorem mask_sum {p : U → ℝ} (mass : ∑ x,p x=1) :
    (∑ x,∑ y,maskCharge p x y)=2*(1-∑ x,p x^2) := by
  have h (x y) : maskCharge p x y =
      2*p x*p y - if x=y then 2*p x^2 else 0 := by
    by_cases hx : x=y
    · subst y
      simp [maskCharge]
      ring
    · simp [maskCharge,hx]
  have j (x : U) : (∑ y,maskCharge p x y) = 2*p x-2*p x^2 := by
    simp only [h,sum_sub_distrib,←mul_sum,mass,mul_one,sum_ite_eq,mem_univ,ite_true]
  simp_rw [j,sum_sub_distrib,←mul_sum,mass]
  ring

theorem mask_entropy {p : U → ℝ} (nn : ∀ x,0≤p x) (mass : ∑ x,p x=1) :
    (∑ x,∑ y,maskCharge p x y)*log 2 ≤ ∑ x,inkNats (p x) := by
  have h := merging_price p nn univ mass.le
  rw [mass,show inkNats 1=0 by simp [inkNats]] at h
  rw [mask_sum mass]
  linarith

theorem mask_direction {p f : U → ℝ} (mass : ∑ x,p x=1)
    (sign : ∀ x,f x^2=1) :
    (∑ x,∑ y,maskCharge p x y*sepCharge f x y)=1-(∑ x,p x*f x)^2 := by
  have h (x y) : maskCharge p x y*sepCharge f x y =
      p x*p y-p x*f x*(p y*f y) := by
    by_cases hx : x=y
    · subst y
      rw [show maskCharge p x x=0 by simp [maskCharge],zero_mul]
      linear_combination (p x)^2 * sign x
    · simp only [maskCharge,hx,↓reduceIte,sepCharge]
      ring
  simp_rw [h,sum_sub_distrib,←mul_sum,mass,mul_one,←sum_mul]
  rw [mass]
  ring

def maskWeight (μ : R → ℝ) (p : R → U → ℝ) (x y : U) :=
  ∑ r,μ r * maskCharge (p r) x y

theorem mask_average (μ : R → ℝ) (p : R → U → ℝ) (g : U → U → ℝ) :
    (∑ x,∑ y,maskWeight μ p x y*g x y)=
      ∑ r,μ r*∑ x,∑ y,maskCharge (p r) x y*g x y := by
  unfold maskWeight
  simp_rw [sum_mul,mul_sum,← mul_assoc]
  rw [sum_comm (f:=fun r x => ∑ y, μ r * maskCharge (p r) x y * g x y)]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]

theorem mask_certificate {μ : R → ℝ} {p : R → U → ℝ}
    (nn : ∀ x,0≤μ x) (mass : ∑ r,μ r=1)
    (pn : ∀ r x,0≤p r x) (rows : ∀ r,∑ x,p r x=1) :
    (∀ x y, 0≤maskWeight μ p x y) ∧
    (∑ x,∑ y,maskWeight μ p x y)*log 2 ≤ ∑ r,μ r*∑ x,inkNats (p r x) ∧
    ∀ f : U → ℝ, (∀ x,f x^2=1) →
      (∑ x,∑ y,maskWeight μ p x y*sepCharge f x y) = 1-Energy μ p f := by
  refine ⟨fun x y => sum_nonneg fun r _ => mul_nonneg (nn r) ?_,?_,?_⟩
  · unfold maskCharge
    split
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (by norm_num) (pn r x)) (pn r y)
  · have t := mask_average μ p (fun _ _ => 1)
    simp only [mul_one] at t
    rw [t,sum_mul]
    apply sum_le_sum
    intro r _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mask_entropy (pn r) (rows r)) (nn r)
  intro f sign
  rw [mask_average]
  simp_rw [fun r => mask_direction (rows r) sign,mul_sub,mul_one,sum_sub_distrib,mass]
  rfl

end
end Suspension
