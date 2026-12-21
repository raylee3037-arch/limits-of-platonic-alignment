import Grid
import Mathlib.Tactic.FieldSimp

/-! The grid channel has a closed form for its largest nonconstant correlation.
Only finite sums and orthogonal decompositions are needed. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
open scoped BigOperators
variable {G : Type} [AddCommGroup G] [Fintype G] (hc : ∀ a : G, a+a+a = 0)

theorem grid_cross_bound (hn : (3 : ℝ) ≤ Fintype.card G) (f g : Cell G → ℝ)
    (hf : 𝔼 a, f a = 0) (hg : 𝔼 a, g a = 0) :
    2 * linkM (grid hc) f g ≤ gridRho G * (energy f + energy g) := by
  let T := linkM (grid hc)
  have hp : 𝔼 a, (f+g) a = 0 := by simp [expect_add_distrib,hf,hg]
  have hm : 𝔼 a, (f-g) a = 0 := by simp [expect_sub_distrib,hf,hg]
  have ep : T (f+g) (f+g) = T f f + T g f + (T f g + T g g) := by
    simp only [T,linkM,Pi.add_apply,mul_add,add_mul,expect_add_distrib]
  have em : T (f-g) (f-g) = T f f - T g f - (T f g - T g g) := by
    simp only [T,linkM,Pi.sub_apply,mul_sub,sub_mul,expect_sub_distrib]
  have hp' := (grid_diag hc hn hp).2
  have hm' := (grid_diag hc hn hm).1
  rw [energy_plus] at hp'
  rw [energy_minus] at hm'
  unfold T at ep em
  linarith only [ep,em,hp',hm',grid_sym hc f g]

def trit (i : Fin 3) : ℝ :=
  if i = 0 then √(3/2 : ℝ) else if i = 1 then -√(3/2 : ℝ) else 0

theorem trit_unit : unit trit := by
  constructor
  · rw [Fintype.expect_eq_sum_div_card,Fin.sum_univ_three]
    norm_num [trit]
  · rw [energy,dotM,Fintype.expect_eq_sum_div_card,Fin.sum_univ_three]
    norm_num [trit,← sq,div_pow]

theorem grid_attain :
    ∃ f : Cell G → ℝ, unit f ∧ linkM (grid hc) f f = gridRho G := by
  let f : Cell G → ℝ := fromRow trit
  have hr : row f = trit := by
    funext i
    exact Fintype.expect_const (ι := G) (trit i)
  have hc' : col f = 0 := by
    funext j
    exact trit_unit.1
  have ef : energy f = 1 := (fromRow_energy trit).trans trit_unit.2
  refine ⟨f,⟨(row_avg f).symm.trans (hr ▸ trit_unit.1),ef⟩,?_⟩
  have e := grid_form hc f f
  rw [hr,hc',show dotM (0 : G → ℝ) 0 = 0 by simp [dotM],
    show dotM trit trit = 1 from trit_unit.2,show dotM f f = 1 from ef] at e
  rw [gridRho,eq_div_iff (by positivity)]
  linarith only [e]

theorem grid_sharp (hn : 3 ≤ Fintype.card G) : Sharp (grid hc) (gridRho G) := by
  have he : (3 : ℝ) ≤ Fintype.card G := by exact_mod_cast hn
  refine ⟨?_,grid_cross_bound hc he,grid_attain hc⟩
  exact div_nonneg (by linarith only [he]) (by positivity)

abbrev Columns (k : ℕ) := Fin (k+1) → Fin 3

theorem char_three (k : ℕ) (x : Columns k) : x+x+x = 0 := by
  funext i
  have h (a : Fin 3) : a+a+a = 0 := by decide +revert
  exact h (x i)

theorem columns_card (k : ℕ) : Fintype.card (Columns k) = 3^(k+1) := by
  simp [Columns]

theorem columns_ge (k : ℕ) : 3 ≤ Fintype.card (Columns k) := by
  rw [columns_card,pow_succ]
  have ht : 1 ≤ 3^k := Nat.one_le_pow k 3 (by decide)
  omega

theorem grid_formula (k : ℕ) :
    2 - 2 * gridRho (Columns k) = 6 / ((3:ℝ)^(k+1)+2) ∧
    2 - gridRho (Columns k) = 1 + 3 / ((3:ℝ)^(k+1)+2) := by
  rw [gridRho,columns_card,Nat.cast_pow,Nat.cast_ofNat]
  constructor <;> field_simp <;> ring

end
end Approx
