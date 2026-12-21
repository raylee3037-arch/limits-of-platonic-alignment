import MaskCover
import Dyadic
import ParityLog

/-! The reverse construction. A fresh coin selects one of two
translations. Its bit recovers the input exactly. The coin is
unnecessary on a singleton. -/
namespace Suspension
noncomputable section
open Finset Real
open scoped Classical

variable {d : ℕ} {R : Type} [Fintype R]

def shiftLog (δ : Bits d) (coin : Bool) (x : Bits d) :=
  if coin then flipWord x δ else x

theorem shift_recover (δ : Bits d) (b : Bool) (x : Bits d) :
    shiftLog δ b (shiftLog δ b x)=x := by
  cases b <;> simp [shiftLog,undo_flip]

theorem sign_swap (x m : Bits d) : contrast x m=contrast m x := by
  apply prod_congr rfl
  intro i _
  cases x i <;> cases m i <;> simp [signAt]

theorem mask_orthogonal (m n : Bits d) :
    (∑ x, contrast m x*contrast n x) = if m=n then (2:ℝ)^d else 0 := by
  by_cases e : m=n
  · subst n
    simp [←sq,contrast_sq]
  have h : flipWord m n≠flatWord d := by
    intro z
    apply e
    funext i
    have a := congrFun z i
    unfold flipWord flatWord at a
    simpa using a
  simp only [e,↓reduceIte,←flip_factor]
  exact contrast_center h

def pairMean (δ m x : Bits d) :=
  (contrast m x+contrast m (flipWord x δ))/2

theorem mean_factor (δ m x : Bits d) :
    pairMean δ m x=(1+contrast m δ)/2*contrast m x := by
  rw [pairMean,sign_swap m (flipWord x δ),flip_factor,sign_swap x m,sign_swap δ m]
  ring

theorem mean_orthogonal (δ m n : Bits d) :
    (∑ x, pairMean δ m x*pairMean δ n x)/(2:ℝ)^d =
      if m=n then (1+contrast m δ)/2 else 0 := by
  have e (x) : pairMean δ m x*pairMean δ n x=
      (1+contrast m δ)/2*((1+contrast n δ)/2)*(contrast m x*contrast n x) := by
    rw [mean_factor,mean_factor]
    ring
  simp_rw [e,←mul_sum,mask_orthogonal]
  by_cases h : m=n
  · subst n
    simp only [↓reduceIte]
    rw [mul_div_cancel_right₀ _ (by positivity)]
    nlinarith [contrast_sq m δ]
  · simp [h]

def releasedEntry (w : Bits d → Bits d → ℝ) (m n : Bits d) :=
  (1-∑ x,∑ y,w x y)*((∑ x,contrast m x*contrast n x)/(2:ℝ)^d)+
  ∑ x, ∑ y,w x y*((∑ z, pairMean (flipWord x y) m z*
    pairMean (flipWord x y) n z)/(2:ℝ)^d)

theorem release_gram (w : Bits d → Bits d → ℝ) (m n : Bits d) :
    releasedEntry w m n =
      if m=n then 1-∑ x,∑ y,w x y*sepCharge (contrast m) x y else 0 := by
  unfold releasedEntry
  simp_rw [mask_orthogonal,mean_orthogonal]
  by_cases h : m=n
  · subst n
    have ex (x y) : w x y*((1+contrast m (flipWord x y))/2) =
        w x y-w x y*sepCharge (contrast m) x y := by
      rw [sepCharge,sign_swap m (flipWord x y),flip_factor,sign_swap x m,sign_swap y m]
      ring
    simp only [↓reduceIte,ex,sum_sub_distrib,div_self (by positivity : (2:ℝ)^d≠0)]
    ring
  · simp [h]

theorem one_slot_release {μ : R → ℝ} {p : R → Bits d → ℝ}
    (nn : ∀ x,0≤μ x) (mass : ∑ r,μ r=1)
    (pn : ∀ r x,0≤p r x) (rows : ∀ r,∑ x,p r x=1)
    (bill : (∑ r,μ r*∑ x,inkNats (p r x)) ≤ log 2) :
    ∃ w : Bits d → Bits d → ℝ,
      (∀ x y, 0≤w x y) ∧ (∑ x,∑ y,w x y) ≤ 1 ∧
      (∑ x,∑ y,w x y)*log 2 ≤ ∑ r,μ r*∑ x,inkNats (p r x) ∧
      ∀ m n, releasedEntry w m n=
        if m=n then Energy μ p (contrast m) else 0 := by
  obtain ⟨a,b,c⟩ := mask_certificate nn mass pn rows
  have h := b.trans bill
  refine ⟨maskWeight μ p,a,?_,b,?_⟩
  · apply le_of_mul_le_mul_right _ (show 0 < log 2 by positivity)
    simpa using h
  intro m n
  rw [release_gram,c (contrast m) (contrast_sq m),sub_sub_cancel]

end
end Suspension
