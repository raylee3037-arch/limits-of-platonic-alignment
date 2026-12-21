import Coordinate
import Path

/-! The minimum is achieved over all functions and all fixed orthogonal maps.
No optimizer, data split, or parameter count occurs in the statement. -/
namespace Align
noncomputable section
open Finset Blind
open scoped Matrix

variable {I : Type} [Fintype I] {L : I → I → I} {ε : ℝ} {m : ℕ}

def risk (T : Tri I) (f : I → Vec m) (g : I × I → Vec m) (Q : Rotation m) : ℝ :=
  avg T (fun a b => ‖f a - Q (g b)‖ ^ 2)

/-- The constraints use exactly the two marginals verified in Coordinate.lean. -/
def values (T : Tri I) (m : ℕ) : Set ℝ :=
  {r | ∃ (f : I → Vec m) (g : I × I → Vec m) (Q : Rotation m),
    White (unif I) f ∧ White (unif (I × I)) g ∧ risk T f g Q = r}

def cleanError (L : I → I → I) (f : I → Vec m) (g : I × I → Vec m) (Q : Rotation m) :=
  ∑ b : I × I, unif (I × I) b * ‖f (L b.1 b.2) - Q (g b)‖^2

variable [DecidableEq I] {S : Matrix I I ℝ}

theorem mix_expect (L : I → I → I) (h : Conference S) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1)
    (u : I → I × I → ℝ) :
    avg (cube L (turn S ε)) u =
      (1-ε) * (∑ b : I × I, unif (I × I) b * u (L b.1 b.2) b) +
        ε * (∑ b : I × I, unif (I × I) b * ∑ a, unif I a * u a b) := by
  have e (b : I × I) :
      (∑ a, (cube L (turn S ε) a b.1 b.2)^2 * u a b) =
        (1-ε) * u (L b.1 b.2) b + ε * ∑ a, unif I a * u a b := by
    simp only [cube,turn_sq h h₀ h₁,add_mul,sum_add_distrib,delta,unif,
      mul_ite,mul_zero,mul_one,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
    simp only [← mul_sum]
    ring
  rw [avg_columns]
  simp only [e,mul_add,sum_add_distrib,mul_left_comm (unif (I × I) _) (1-ε),
    mul_left_comm (unif (I × I) _) ε, ← mul_sum]

variable [Nonempty I]

theorem risk_formula (L : I → I → I) (h : Conference S) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1)
    {f : I → Vec m} {g : I × I → Vec m} (hf : White (unif I) f)
    (hg : White (unif (I × I)) g) (Q : Rotation m) :
    risk (cube L (turn S ε)) f g Q = (1-ε) * cleanError L f g Q + 2*m*ε := by
  rw [risk,mix_expect L h h₀ h₁,
    independent_loss (unif_one I) (unif_one (I × I)) hf hg Q]
  rw [cleanError, mul_comm ε]

theorem sharp (l : Latin L) (h : Conference S) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1)
    (hm : m + 1 ≤ Fintype.card I) :
    IsLeast (values (cube L (turn S ε)) m) (2*m*ε) := by
  constructor
  · obtain ⟨f,hf⟩ := (white_iff (unif_pos (I := I)) m).mpr hm
    refine ⟨f,fun b => f (L b.1 b.2),LinearIsometryEquiv.refl ℝ _,hf,white_latin l hf,?_⟩
    rw [risk_formula L h h₀ h₁ hf (white_latin l hf)]
    simp [cleanError]
  · rintro _ ⟨f,g,Q,hf,hg,rfl⟩
    rw [risk_formula L h h₀ h₁ hf hg]
    exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr h₁)
      (sum_nonneg (fun b _ => mul_nonneg (unif_pos b).le (sq_nonneg _))))

/-- One and the same family witnesses the discontinuity of exact existence and
the continuous, sharp approximate error at every admissible output dimension. -/
theorem exact_and_approx (n : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (T : ℝ → Tri I),
      Fintype.card I = 2^n ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      grams (T ε) = grams (T 0) ∧ observations (T ε) = observations (T 0) ∧
      (∀ m, Split (T ε) m ↔ m = 0 ∨ (ε = 0 ∧ m + 1 ≤ 2^n)) ∧
      (∀ m : ℕ, m + 1 ≤ 2^n → IsLeast (values (T ε) m) (2*m*ε)) := by
  obtain ⟨I,f,d,S,hd,h⟩ := conference_exists n
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [hd]; positivity)
  obtain ⟨L,l⟩ := latin_exists I
  refine ⟨I,f,fun ε => cube L (turn S ε),hd,fun ε h₀ h₁ => ?_⟩
  simp only [turn_zero]
  exact ⟨(path_same l h h₀ h₁).1,(path_same l h h₀ h₁).2,fun m => by
    rw [path_iff l h h₀ h₁,hd], fun m hm => sharp l h h₀ h₁ (hd.symm ▸ hm)⟩

end
end Align
