import Exposure
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! A setting is a nonconstant sign contrast of a finite binary word.
The crucial positivity sum is proved by separating coordinates. -/
namespace Suspension
noncomputable section
open Finset
open scoped Classical

abbrev Bits (d : ℕ) := Fin d → Bool
def signAt (b x : Bool) : ℝ := if b && x then -1 else 1
def flatWord (d : ℕ) : Bits d := fun _ => false
variable {d : ℕ} {G : Type} [Fintype G]

def contrast (m x : Bits d) := ∏ j, signAt (m j) (x j)
def signal (p : Bits d → ℝ) (m : Bits d) := ∑ x, p x*contrast m x

theorem sign_sq (x y : Bool) : (signAt x y)^2=1 := by
  cases x <;> cases y <;> norm_num [signAt]

theorem contrast_sq (m x : Bits d) : (contrast m x)^2=1 := by
  simp [contrast,← prod_pow,sign_sq]

theorem contrast_abs (m x : Bits d) : |contrast m x|=1 := by
  nlinarith [sq_abs (contrast m x),contrast_sq m x,abs_nonneg (contrast m x)]

theorem flat_signal {p : Bits d → ℝ} (total : ∑ x, p x=1) :
    signal p (flatWord d)=1 := by
  simpa [contrast,flatWord,signAt,signal] using total

theorem signal_cap {p : Bits d → ℝ} (nn : ∀ x, 0≤p x)
    (total : ∑ x, p x=1) (m : Bits d) :
    (signal p m)^2≤1 := by
  have t : |signal p m| ≤ 1 := by
    unfold signal
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    simp only [abs_mul,abs_of_nonneg (nn _),contrast_abs,mul_one,total,le_refl]
  nlinarith [sq_abs (signal p m),abs_nonneg (signal p m)]

theorem bits_count (d : ℕ) : Fintype.card (Bits d)=2^d := by
  simp [Bits]

theorem characters_same (x : G → Bits d) :
    (∑ m : Bits d, ∏ g, contrast m (x g)*contrast m (x g))=(2:ℝ)^d := by
  simp [← sq,contrast_sq]

theorem signs_nonneg (x y : G → Bool) :
    0 ≤ ∑ b : Bool, ∏ g, signAt b (x g)*signAt b (y g) := by
  let t := ∏ g, signAt true (x g)*signAt true (y g)
  have a : t^2=1 := by simp [t,←prod_pow,mul_pow,sign_sq]
  have e : (∏ g, signAt false (x g)*signAt false (y g))=1 := by simp [signAt]
  rw [Fintype.sum_bool,e]
  change 0 ≤ t+1
  nlinarith

theorem characters_nonneg (x y : G → Bits d) :
    0 ≤ ∑ m : Bits d, ∏ g, contrast m (x g)*contrast m (y g) := by
  let f (j : Fin d) (b) := ∏ g, signAt b (x g j)*signAt b (y g j)
  have e (m : Bits d) :
      (∏ g, contrast m (x g)*contrast m (y g))=∏ j, f j (m j) := by
    simp only [contrast,← prod_mul_distrib]
    rw [prod_comm]
  simp_rw [e]
  rw [← Fintype.prod_sum f]
  exact prod_nonneg (fun j _ => signs_nonneg (fun g => x g j) (fun g => y g j))

theorem product_expansion (p : G → Bits d → ℝ) (m : Bits d) :
    (∏ g, signal (p g) m) =
      ∑ x : G → Bits d, (∏ g, p g (x g))*(∏ g, contrast m (x g)) := by
  simp only [signal, Fintype.prod_sum (fun g x => p g x*contrast m x),prod_mul_distrib]

end
end Suspension
