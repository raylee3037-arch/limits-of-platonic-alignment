import Moments

/-! A terminal label carries two independent candidate inputs and one private
coordinate. A single centered scalar has a shared budget across the two inputs. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
open scoped BigOperators

abbrev Mark (A D : Type) := A × A × D
abbrev Edge (A D : Type) := A × D
abbrev Records (A D : Type) := Edge A D × Edge A D × Edge A D

variable {A D : Type} [Fintype A] [Fintype D]
def flipMark : Mark A D ≃ Mark A D :=
  ⟨fun t => (t.2.1,t.1,t.2.2),fun t => (t.2.1,t.1,t.2.2),fun _ => rfl,fun _ => rfl⟩

def leftM (f : Mark A D → ℝ) : A → ℝ := row f
def rightM (f : Mark A D → ℝ) : A → ℝ := row (f ∘ flipMark)

theorem reassociate_avg (h : Mark A D → ℝ) :
    𝔼 z : (A × A) × D, h (z.1.1,z.1.2,z.2) = 𝔼 z, h z :=
  Fintype.expect_equiv (Equiv.prodAssoc A A D) _ _ fun _ => rfl

theorem left_center {f : Mark A D → ℝ} (hf : unit f) :
    𝔼 a, leftM f a = 0 := (row_avg f).trans hf.1

theorem right_center {f : Mark A D → ℝ} (hf : unit f) :
    𝔼 a, rightM f a = 0 := by
  rw [rightM,row_avg,← hf.1]
  exact Fintype.expect_equiv flipMark _ _ fun _ => rfl

theorem split_budget [Nonempty A] [Nonempty D] {f : Mark A D → ℝ} (hf : unit f) :
    energy (leftM f) + energy (rightM f) ≤ 1 := by
  let h (z : (A × A) × D) := f (z.1.1,z.1.2,z.2)
  have hm : 𝔼 z, row h z = 0 := (row_avg h).trans ((reassociate_avg f).trans hf.1)
  have e : energy h = 1 := (reassociate_avg (fun t => f t * f t)).trans hf.2
  have hl : leftM f = row (row h) := by
    ext a
    exact prodAvg (fun t : A × D => f (a,t))
  have hr : rightM f = col (row h) := by
    ext b
    exact prodAvg (fun t : A × D => f (t.1,b,t.2))
  rw [hl,hr]
  exact (projection_budget hm).trans ((row_le h).trans e.le)

def oneSide (D : Type) (g : A → ℝ) : Mark A D → ℝ := fun t => g t.1
def bothSides (D : Type) (g : A → ℝ) : Mark A D → ℝ :=
  fun t => (1 / √2) * (g t.1 + g t.2.1)

theorem half_sq : (1 / √2)^2 = (1/2 : ℝ) := by
  rw [div_pow,one_pow,Real.sq_sqrt (by norm_num)]

variable [Nonempty A] [Nonempty D]

theorem one_unit (D : Type) [Fintype D] [Nonempty D] {g : A → ℝ} (hg : unit g) :
    unit (oneSide D g) := by
  constructor
  · rw [prodAvg]
    simp only [oneSide,Fintype.expect_const,hg.1]
  · exact (fromRow_energy (B := A × D) g).trans hg.2

theorem left_one (g : A → ℝ) : leftM (oneSide D g) = g := by
  funext a
  exact Fintype.expect_const (ι := A × D) (g a)

theorem both_unit (D : Type) [Fintype D] [Nonempty D] {g : A → ℝ} (hg : unit g) :
    unit (bothSides D g) := by
  let v : A × A → ℝ := fromRow g + fromCol g
  have hc : 𝔼 z, v z = 0 := by
    rw [prodAvg]
    simp only [v,Pi.add_apply,fromRow,fromCol,expect_add_distrib,Fintype.expect_const,hg.1,
      add_zero]
  have hv : energy v = 2 := by
    unfold v
    rw [energy_plus,fromRow_energy,fromCol_energy,row_col_dot,hg.1,hg.2]
    norm_num
  constructor
  · rw [← reassociate_avg,prodAvg]
    change (𝔼 z, 𝔼 _ : D, (1 / √2) * v z) = 0
    simp only [Fintype.expect_const,← mul_expect,hc,mul_zero]
  · let w (z : A × A) := (1 / √2) * v z
    have hw : energy w = 1 := by
      unfold w
      rw [energy_mul,half_sq,hv]
      norm_num
    exact (reassociate_avg (fun t => bothSides D g t * bothSides D g t)).symm.trans
      ((fromRow_energy (B := D) w).trans hw)

theorem left_both {g : A → ℝ} (hg : unit g) :
    leftM (bothSides D g) = fun a => (1 / √2) * g a := by
  funext a
  unfold leftM row
  rw [prodAvg]
  simp only [bothSides,Fintype.expect_const,← mul_expect,expect_add_distrib,hg.1,add_zero]

theorem right_both {g : A → ℝ} (hg : unit g) :
    rightM (bothSides D g) = fun a => (1 / √2) * g a := by
  have e : bothSides D g ∘ flipMark = bothSides D g := by
    ext t
    change (1 / √2) * (g t.2.1 + g t.1) = _
    rw [add_comm]
    rfl
  unfold rightM
  rw [e]
  exact left_both hg

end
end Approx
