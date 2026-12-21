import Cause
import ContextSharp
import Hidden
import ProductNoise
import ThreeViews
import Observable
import Decision

/-! Entry point. All conclusions below concern the *same* family of coefficients.
The original context experiment is Align.context64. For the general criteria see
Align.rotation_iff_gram, Align.faithful_iff, Align.joint_iff, Align.star_suffices. -/
namespace Align
noncomputable section
open Blind
open scoped Matrix

theorem common_family (n : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
      (L : I → I → I) (S : Matrix I I ℝ),
      Fintype.card I = 2^n ∧ Latin L ∧ Conference S ∧
      (∀ N, IsLeast (ceilings L S N) (1/2)) ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        let T := cube L (turn S ε)
        (turn S ε)ᵀ * turn S ε = 1 ∧
        grams T = grams (cube L 1) ∧ observations T = observations (cube L 1) ∧
        (∀ m, Split T m ↔ m = 0 ∨ (ε = 0 ∧ m + 1 ≤ 2^n)) ∧
        (∀ m, Separate T m ↔ m = 0) ∧
        (∀ m : ℕ, m + 1 ≤ 2^n → IsLeast (values T m) (2*m*ε)) ∧
        (∀ N, IsLeast (errorSums (cube L 1) T N) (hit I ε ^ N)) := by
  obtain ⟨I,f,d,S,hd,h⟩ := conference_exists n
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [hd]; positivity)
  obtain ⟨L,l⟩ := latin_exists I
  refine ⟨I,f,d,L,S,hd,l,h,minimax L h,fun ε h₀ h₁ => ?_⟩
  obtain ⟨hg,ho⟩ := path_same l h h₀ h₁
  exact ⟨turn_orth h h₀ h₁,hg,ho,fun m => by rw [path_iff l h h₀ h₁,hd],
    separated_sites l (turn_orth h h₀ h₁),fun _ hm => sharp l h h₀ h₁ (hd.symm ▸ hm),
    testing_sharp L h h₀ h₁⟩

/-- The original Gram/cut/pair observations cannot decide even yes/no for
any requested dimension from 1 through 63. -/
theorem no_summary_decision :
    ∃ (I : Type) (_ : Fintype I), Fintype.card I = 64 ∧
    ∀ m : ℕ, 1 ≤ m → m ≤ 63 → ¬ ∃ D : Tri I → Prop,
      (∀ T V, grams T = grams V → observations T = observations V → (D T ↔ D V)) ∧
      (∀ T, D T ↔ Split T m) := by
  obtain ⟨I,f,T,hd,hc,hn⟩ := separated64
  refine ⟨I,f,hd,?_⟩
  rintro m hm hd' ⟨D,fixed,correct⟩
  obtain ⟨hg,ho,he⟩ := hn 1 zero_lt_one le_rfl
  have d0 := (correct _).mpr ((hc m).mpr hd')
  have d1 := (fixed _ _ hg ho).mpr d0
  have : m = 0 := (he m).mp ((correct _).mp d1)
  omega

/-- At d=64, the *minimum* number of conditionally independent mixture
components stays fixed while all nonconstant exact common functions disappear.
Every state in the exhibited minimal model can emit every observed pair
at positive noise. -/
theorem source64 :
    ∃ (I : Type) (_ : Fintype I) (T : ℝ → Tri I), Fintype.card I = 64 ∧
    ∀ ε : ℝ, 0 ≤ ε → ε < 1 →
      grams (T ε) = grams (T 0) ∧ observations (T ε) = observations (T 0) ∧
      (∀ m, Split (T ε) m ↔ m = 0 ∨ (ε = 0 ∧ m ≤ 63)) ∧
      (∀ m : ℕ, m ≤ 63 → IsLeast (values (T ε) m) (2*m*ε)) ∧
      (∃ (w : I → ℝ) (r : I → I → ℝ) (s : I → I × I → ℝ),
        Explains (T ε) w r s ∧ (0 < ε → ∀ c a b, 0 < w c * r c a * s c b)) ∧
      (∀ (C : Type) [Fintype C] (w : C → ℝ) (r : C → I → ℝ) (s : C → I × I → ℝ),
        Explains (T ε) w r s → 64 ≤ Fintype.card C) := by
  obtain ⟨I,f,d,S,he,h⟩ := conference_exists 6
  have hd : Fintype.card I = 64 := he
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨L,l⟩ := latin_exists I
  refine ⟨I,f,fun ε => cube L (turn S ε),hd,fun ε h₀ h₁ => ?_⟩
  simp only [turn_zero]
  obtain ⟨hg,ho⟩ := path_same l h h₀ h₁.le
  refine ⟨hg,ho,fun m => ?_,fun _ hm => sharp l h h₀ h₁.le (by omega),
    ⟨_,_,_,noisy_explanation l h h₀ h₁.le,fun hp => positive_emissions L hp h₁.le⟩,
    fun C _ w r s e => ?_⟩
  · rw [path_iff l h h₀ h₁.le]
    have em : m + 1 ≤ Fintype.card I ↔ m ≤ 63 := by omega
    rw [em]
  · exact hd ▸ minimum_states l h h₀ h₁ e

end
end Align
