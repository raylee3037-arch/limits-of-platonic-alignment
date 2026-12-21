import SimultaneousGap
import Mathlib.Tactic.FinCases

/-! A cell of a three-row grid is linked uniformly to the cells in its row
or its column, with the cell itself counted once. Every move closes in three
steps when the column group has exponent dividing three. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
open scoped BigOperators
open Function

abbrev Cell (G : Type) := Fin 3 × G
abbrev Moves (G : Type) := G ⊕ Bool

variable {G : Type} [AddCommGroup G]

def gridStep : Moves G → Cell G
  | .inl a => (0,a)
  | .inr false => (1,0)
  | .inr true => (2,0)

theorem grid_injective : Injective (gridStep (G := G)) := by
  rintro (a | b) (c | d) <;> try cases b
  all_goals try cases d
  all_goals simp [gridStep]

def grid (hc : ∀ a : G, a+a+a = 0) : Tour (Cell G) (Moves G) where
  step := gridStep
  inj := grid_injective
  turn := id
  period _ := rfl
  close t := by
    apply Prod.ext
    · have e (a : Fin 3) : a+a+a = 0 := by decide +revert
      exact e _
    · exact hc _

variable [Fintype G] (hc : ∀ a : G, a+a+a = 0)

theorem grid_sum (f : Cell G → ℝ) (u : Cell G) :
    ∑ d : Moves G, f (u + gridStep d) =
      Fintype.card G * row f u.1 + 3 * col f u.2 - f u := by
  rcases u with ⟨b,g⟩
  have e : ∑ a, f (b,g+a) = ∑ a, f (b,a) :=
    Equiv.sum_comp (Equiv.addLeft g) (fun a => f (b,a))
  have l : ∑ a : Fin 3, f (b+a,g) = ∑ a, f (a,g) :=
    Equiv.sum_comp (Equiv.addLeft b) (fun a => f (a,g))
  have l' : 3 * col f g = f (b,g) + f (b+1,g) + f (b+2,g) := by
    have k := Fintype.card_mul_expect (fun a : Fin 3 => f (a,g))
    rw [Fintype.card_fin,← l,Fin.sum_univ_three,add_zero] at k
    simpa [col,add_assoc] using k
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  simp only [gridStep,Prod.mk_add_mk,add_zero,e,l',row,Fintype.card_mul_expect]
  ring

def gridRho (G : Type) [Fintype G] : ℝ :=
  ((Fintype.card G : ℝ) - 1) / (Fintype.card G + 2)

theorem grid_form (f g : Cell G → ℝ) :
    ((Fintype.card G : ℝ) + 2) * linkM (grid hc) f g =
    Fintype.card G * dotM (row f) (row g) + 3 * dotM (col f) (col g) - dotM f g := by
  rw [← row_dot,← col_dot]
  have size : ((Fintype.card G : ℝ) + 2) = Fintype.card (Moves G) := by
    simp [Moves]
  unfold linkM dotM
  rw [size,mul_expect]
  rw [mul_expect univ (fun a => f a * fromRow (row g) a),
      mul_expect univ (fun a => f a * fromCol (col g) a),
      ← expect_add_distrib,← expect_sub_distrib]
  apply expect_congr rfl
  intro a _
  rw [Fintype.card_mul_expect,← mul_sum]
  change f a * (∑ d : Moves G, g (a + gridStep d)) = _
  rw [grid_sum]
  unfold fromRow fromCol
  ring

theorem grid_sym (f g : Cell G → ℝ) : linkM (grid hc) f g = linkM (grid hc) g f := by
  apply mul_left_cancel₀ (show ((Fintype.card G : ℝ) + 2) ≠ 0 by positivity)
  rw [grid_form,grid_form,dot_swap (row g),dot_swap (col g),dot_swap g]

theorem grid_diag (hn : (3:ℝ) ≤ Fintype.card G) {f : Cell G → ℝ} (hf : 𝔼 z, f z = 0) :
    -gridRho G * energy f ≤ linkM (grid hc) f f ∧
      linkM (grid hc) f f ≤ gridRho G * energy f := by
  have eq := grid_form hc f f
  change _ = _ * energy (row f) + 3 * energy (col f) - energy f at eq
  have hp : 0 < (Fintype.card G : ℝ) + 2 := by positivity
  have he := energy_nonneg f
  have hr := energy_nonneg (row f)
  have ht := energy_nonneg (col f)
  have hb := projection_budget hf
  unfold gridRho
  rw [neg_mul,div_mul_eq_mul_div,← neg_div,div_le_iff₀ hp,
    le_div_iff₀ hp]
  constructor
  · nlinarith only [eq,mul_nonneg (sub_nonneg.mpr hn) he,he,ht,
      mul_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 3) hn) hr]
  · nlinarith only [eq,mul_nonneg (sub_nonneg.mpr hn) ht,
      mul_le_mul_of_nonneg_left hb (le_trans (by norm_num : (0:ℝ) ≤ 3) hn)]

end
end Approx
