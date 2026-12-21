import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
import Rigid

/-! Moments of real functions under a finite uniform law. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
open scoped BigOperators
variable {A B : Type} [Fintype A] [Fintype B]

def dotM (f g : A → ℝ) : ℝ := 𝔼 a, f a * g a

def energy (f : A → ℝ) : ℝ := dotM f f

def unit (f : A → ℝ) : Prop := (𝔼 a, f a) = 0 ∧ energy f = 1

theorem prodAvg (f : A × B → ℝ) :
    𝔼 z, f z = 𝔼 a, 𝔼 b, f (a,b) := by
  rw [← expect_product,univ_product_univ]

theorem dot_swap (f g : A → ℝ) : dotM f g = dotM g f := by
  simp only [dotM,mul_comm]

theorem energy_nonneg (f : A → ℝ) : 0 ≤ energy f :=
  expect_nonneg fun _ _ => mul_self_nonneg _

theorem energy_plus (f g : A → ℝ) :
    energy (f+g) = energy f + 2 * dotM f g + energy g := by
  simp only [energy,dotM,Pi.add_apply]
  rw [mul_expect,← expect_add_distrib,← expect_add_distrib]
  exact expect_congr rfl fun _ _ => by ring

theorem energy_minus (f g : A → ℝ) :
    energy (f-g) = energy f - 2 * dotM f g + energy g := by
  simp only [energy,dotM,Pi.sub_apply]
  rw [mul_expect,← expect_sub_distrib,← expect_add_distrib]
  exact expect_congr rfl fun _ _ => by ring

theorem energy_mul (f : A → ℝ) (c : ℝ) :
    energy (fun a => c * f a) = c^2 * energy f := by
  unfold energy dotM
  rw [mul_expect]
  exact expect_congr rfl fun _ _ => by ring

theorem dot_plus (f g h : A → ℝ) : dotM f (g+h) = dotM f g + dotM f h := by
  simp only [dotM,Pi.add_apply,mul_add,expect_add_distrib]

def row (f : A × B → ℝ) (a : A) : ℝ := 𝔼 b, f (a,b)
def col (f : A × B → ℝ) (b : B) : ℝ := 𝔼 a, f (a,b)
def fromRow (f : A → ℝ) (z : A × B) := f z.1
def fromCol (f : B → ℝ) (z : A × B) := f z.2

theorem row_dot (f : A × B → ℝ) (g : A → ℝ) :
    dotM f (fromRow g) = dotM (row f) g := by
  rw [dotM,prodAvg]
  simp only [dotM,fromRow,row,expect_mul]

theorem col_dot (f : A × B → ℝ) (g : B → ℝ) :
    dotM f (fromCol g) = dotM (col f) g := by
  rw [dotM,prodAvg,expect_comm]
  simp only [dotM,fromCol,col,expect_mul]

theorem fromRow_energy [Nonempty B] (f : A → ℝ) :
    energy (fromRow (B := B) f) = energy f := by
  rw [energy,row_dot,energy]
  rw [show row (fromRow (B := B) f) = f by funext a; exact Fintype.expect_const (ι := B) (f a)]

theorem fromCol_energy [Nonempty A] (f : B → ℝ) :
    energy (fromCol (A := A) f) = energy f := by
  rw [energy,col_dot,energy]
  rw [show col (fromCol (A := A) f) = f by funext b; exact Fintype.expect_const (ι := A) (f b)]

theorem row_col_dot (f : A → ℝ) (g : B → ℝ) :
    dotM (fromRow f) (fromCol g) = (𝔼 a, f a) * 𝔼 b, g b := by
  rw [dotM,prodAvg,Fintype.expect_mul_expect]
  rfl

theorem row_avg (f : A × B → ℝ) : 𝔼 a, row f a = 𝔼 z, f z :=
  (prodAvg f).symm

theorem col_avg (f : A × B → ℝ) : 𝔼 b, col f b = 𝔼 z, f z := by
  rw [prodAvg f,expect_comm]
  rfl

theorem row_le [Nonempty B] (f : A × B → ℝ) : energy (row f) ≤ energy f := by
  have h := energy_nonneg (f - fromRow (row f))
  rw [energy_minus,fromRow_energy,row_dot] at h
  unfold energy at *
  linarith only [h]

theorem projection_budget [Nonempty A] [Nonempty B] {f : A × B → ℝ} (hf : 𝔼 z, f z = 0) :
    energy (row f) + energy (col f) ≤ energy f := by
  have h := energy_nonneg (f - (fromRow (row f) + fromCol (col f)))
  rw [energy_minus,energy_plus,dot_plus,fromRow_energy,fromCol_energy,row_dot,col_dot,
    row_col_dot,row_avg,hf,zero_mul] at h
  unfold energy at *
  linarith only [h]

end
end Approx
