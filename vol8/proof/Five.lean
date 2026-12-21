import Cycle
import Mathlib.Tactic.IntervalCases

/-! The two five-site experiments use line angles in units of π/6.
All signs are tested over the actual Euclidean orthogonal group. -/
namespace Relations
noncomputable section
open Finset Real
def fiveAngles (m : ℕ) (i : ℕ) : ℝ := (if i=4 then (m:ℝ) else i) * π / 6
def bitInt (b : Bool) : ℤ := if b then 1 else 0

theorem five_amount (s : ℕ → Bool) (e : s 5=s 0) :
    excursion s (fiveAngles 4) 5 =
    ((4*bitInt (s 0)-bitInt (s 1)-bitInt (s 2)-bitInt (s 3)-bitInt (s 4) : ℤ):ℝ)*π/6 := by
  have h (b : Bool) (x : ℝ) : (if b then x else 0)=(bitInt b:ℝ)*x := by
    cases b <;> simp [bitInt]
  simp only [excursion,sum_range_succ,sum_range_zero,h,fiveAngles]
  norm_num [e]
  ring

theorem constant_five : ∀ a b c d e : Bool,
    (4*bitInt a-bitInt b-bitInt c-bitInt d-bitInt e)%6=0 →
      b=a ∧ c=a ∧ d=a ∧ e=a := by decide

theorem good_five : circleRigid 5 (fiveAngles 4) := by
  rw [circle_rigid_iff]
  rintro s e ⟨k,r⟩ i hi
  let n := 4*bitInt (s 0)-bitInt (s 1)-bitInt (s 2)-bitInt (s 3)-bitInt (s 4)
  rw [five_amount s e] at r
  have a : (n:ℝ)*π=(6*(k:ℝ))*π := by
    unfold n
    linarith
  have z := mul_right_cancel₀ pi_ne_zero a
  have g : n=(6:ℤ)*k := by exact_mod_cast z
  have f : n%6=0 := by omega
  obtain ⟨h1,h2,h3,h4⟩ := constant_five (s 0) (s 1) (s 2) (s 3) (s 4) f
  interval_cases i <;> first | rfl | assumption

theorem bad_five : ¬ circleRigid 5 (fiveAngles 2) := by
  rw [circle_rigid_iff]
  intro h
  let s (i : ℕ) := decide (i=1 ∨ i=4)
  have a : excursion s (fiveAngles 2) 5=0 := by
    norm_num [excursion,sum_range_succ,s,fiveAngles]
    ring
  have q := h s rfl ⟨0,by simpa using a⟩ 1 (by decide)
  exact Bool.false_ne_true q.symm

end
end Relations
