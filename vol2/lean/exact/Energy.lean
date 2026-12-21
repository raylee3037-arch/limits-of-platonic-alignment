import Whitening
import Latin
import Mathlib.Tactic.FieldSimp

/-! An independent draw contributes exactly 2m to the squared difference of
two m-dimensional whitened vectors, for every fixed orthogonal map. -/
namespace Align
noncomputable section
open Finset
open scoped InnerProductSpace
variable {I J : Type} [Fintype I] [Fintype J] {m : ℕ}

def unif (I : Type) [Fintype I] (_ : I) : ℝ := 1 / Fintype.card I

theorem unif_pos (i : I) : 0 < unif I i := by
  have : Nonempty I := ⟨i⟩
  have hd : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  exact one_div_pos.mpr hd

theorem unif_one (I : Type) [Fintype I] [Nonempty I] : ∑ i, unif I i = 1 := by
  have hd : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [unif,hd]

theorem white_energy {p : I → ℝ} {f : I → Vec m} (h : White p f) :
    (∑ i, p i * ‖f i‖^2) = (m : ℝ) := by
  simp only [← real_inner_self_eq_norm_sq,inner_coords,mul_sum]
  rw [sum_comm]
  simp [h.2]

theorem centered_inner {p : I → ℝ} {f : I → Vec m} (h : White p f) (y : Vec m) :
    ∑ i, p i * ⟪f i,y⟫_ℝ = 0 := by
  simp only [inner_coords,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp [← sum_mul,h.1]

theorem against_fixed {p : I → ℝ} (hp : ∑ i, p i = 1) {f : I → Vec m}
    (h : White p f) (y : Vec m) :
    (∑ i, p i * ‖f i - y‖^2) = m + ‖y‖^2 := by
  simp only [norm_sub_sq_real,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    mul_left_comm (p _) 2, ← sum_mul, ← mul_sum,white_energy h,centered_inner h,hp]
  ring

theorem independent_loss {p : I → ℝ} {q : J → ℝ}
    (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1) {f : I → Vec m} {g : J → Vec m}
    (hf : White p f) (hg : White q g) (Q : Rotation m) :
    (∑ j, q j * ∑ i, p i * ‖f i - Q (g j)‖^2) = 2*m := by
  simp only [against_fixed hp hf,Q.norm_map,mul_add,sum_add_distrib,← sum_mul,hq,
    white_energy hg]
  ring

theorem latin_expect [Nonempty I] {L : I → I → I} (l : Latin L) (u : I → ℝ) :
    (∑ b : I × I, unif (I × I) b * u (L b.1 b.2)) = ∑ i, unif I i * u i := by
  have hd : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Fintype.sum_prod_type]
  simp only [unif,Fintype.card_prod,Nat.cast_mul,← mul_sum,latin_row l _ u,
    sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem white_latin [Nonempty I] {L : I → I → I} (l : Latin L)
    {f : I → Vec m} (hf : White (unif I) f) :
    White (unif (I × I)) (fun b : I × I => f (L b.1 b.2)) := by
  constructor
  · intro i
    exact (latin_expect l (fun a => f a i)).trans (hf.1 i)
  · intro i j
    exact (latin_expect l (fun a => f a i * f a j)).trans (hf.2 i j)

end
end Align
