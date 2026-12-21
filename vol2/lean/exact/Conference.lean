import Cuts
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! A skew conference matrix in each order 2^n. It realizes an entire
uniform-replacement channel as the entrywise squares of one orthogonal map.
Nothing about the existence of a matrix design is assumed. -/
namespace Align
noncomputable section
open Matrix
open scoped Matrix
variable {I : Type} [Fintype I] [DecidableEq I]

structure Conference (S : Matrix I I ℝ) : Prop where
  skew : Sᵀ = -S
  diag : ∀ i, S i i = 0
  off : ∀ i j, i ≠ j → S i j ^ 2 = 1
  square : S * S = (1 - (Fintype.card I : ℝ)) • (1 : Matrix I I ℝ)

def double (S : Matrix I I ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  fromBlocks S (S + 1) (S - 1) (-S)

theorem double_conf {S : Matrix I I ℝ} (h : Conference S) : Conference (double S) := by
  constructor
  · rw [double,fromBlocks_transpose,fromBlocks_neg,transpose_add,transpose_sub,
      transpose_neg,transpose_one,h.skew,fromBlocks_inj]
    constructor
    · rfl
    refine ⟨?_,?_,rfl⟩ <;> abel
  · rintro (i|i) <;> simp [double,h.diag]
  · rintro (i|i) (j|j) hij
    · exact h.off i j (fun e => hij (congrArg Sum.inl e))
    · by_cases e : i = j
      · subst j; simp [double,h.diag]
      · simp [double,one_apply,e,h.off i j e]
    · by_cases e : i = j
      · subst j; simp [double,h.diag]
      · simp [double,one_apply,e,h.off i j e]
    · have e : i ≠ j := fun a => hij (congrArg Sum.inr a)
      simp [double,h.off i j e]
  · have diag : S*S + S*S - 1 =
        (1 - (Fintype.card (I ⊕ I) : ℝ)) • (1 : Matrix I I ℝ) := by
      rw [h.square]
      ext i j
      simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
        Fintype.card_sum,Nat.cast_add]
      ring
    rw [double,fromBlocks_multiply,← fromBlocks_one (l := I) (m := I),
      fromBlocks_smul,smul_zero,fromBlocks_inj]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one, neg_neg]
    rw [← diag]
    refine ⟨?_,?_,?_,?_⟩ <;> abel

theorem conference_exists (n : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (S : Matrix I I ℝ),
      Fintype.card I = 2^n ∧ Conference S := by
  induction n with
  | zero =>
    refine ⟨Unit,inferInstance,inferInstance,0,by simp,by simp,by simp,?_,by simp⟩
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  | succ n ih =>
    obtain ⟨I,f,d,S,hd,h⟩ := ih
    exact ⟨I ⊕ I,inferInstance,inferInstance,double S,
      by rw [Fintype.card_sum,hd,pow_succ]; omega, double_conf h⟩

def turn (S : Matrix I I ℝ) (ε : ℝ) : Matrix I I ℝ :=
  Real.sqrt (1-ε+ε/Fintype.card I) • (1 : Matrix I I ℝ) +
    Real.sqrt (ε/Fintype.card I) • S

theorem turn_zero (S : Matrix I I ℝ) : turn S 0 = 1 := by simp [turn]

theorem turn_sq {S : Matrix I I ℝ} (h : Conference S) {ε : ℝ}
    (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) (i j : I) :
    turn S ε i j ^ 2 = (1-ε) * Blind.delta i j + ε/Fintype.card I := by
  have hε : 0 ≤ ε/(Fintype.card I : ℝ) := by positivity
  by_cases e : i = j
  · subst j
    simp [turn,h.diag,Blind.delta,Real.sq_sqrt (add_nonneg (sub_nonneg.mpr h₁) hε)]
  · simp only [turn,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,one_apply,Blind.delta,e,ite_false,
      mul_zero,zero_add,mul_pow,Real.sq_sqrt hε,h.off i j e,mul_one]

theorem turn_orth [Nonempty I] {S : Matrix I I ℝ} (h : Conference S) {ε : ℝ}
    (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) : (turn S ε)ᵀ * turn S ε = 1 := by
  have hε : 0 ≤ ε/(Fintype.card I : ℝ) := by positivity
  have hd : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [turn,transpose_add,transpose_smul,transpose_one,h.skew,smul_neg,
    Matrix.add_mul,Matrix.mul_add,Matrix.neg_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,h.square]
  ext i j
  simp only [Matrix.add_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul]
  set a := Real.sqrt (1-ε+ε/Fintype.card I)
  set b := Real.sqrt (ε/Fintype.card I)
  have ha : a^2 = 1-ε+ε/Fintype.card I := Real.sq_sqrt (add_nonneg (sub_nonneg.mpr h₁) hε)
  have hb : b^2 = ε/Fintype.card I := Real.sq_sqrt hε
  have eq : a^2 - b^2 * (1-(Fintype.card I : ℝ)) = 1 := by
    rw [ha,hb]
    field_simp
    ring
  linear_combination (1 : Matrix I I ℝ) i j * eq

end
end Align
