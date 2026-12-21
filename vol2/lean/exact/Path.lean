import Triple
import Latin
import Conference

/-! Existence versus nonexistence with identical cut summaries, without
any shared raw coordinate. All examples lie on one local orthogonal orbit. -/
namespace Align
noncomputable section
open Finset Blind
open scoped Matrix
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {L : I → I → I}
  {S : Matrix I I ℝ} {ε : ℝ}

omit [Fintype I] [Nonempty I] in
theorem clean_support (L : I → I → I) (i j k : I) :
    cube L 1 i j k ≠ 0 ↔ i = L j k := by
  simp [cube,Matrix.one_apply]

theorem clean_split (l : Latin L) (m : ℕ) :
    Split (cube L 1) m ↔ m + 1 ≤ Fintype.card I := by
  obtain ⟨j⟩ := ‹Nonempty I›
  have c (s : Event (cube L 1)) : s.val.1 = L s.val.2.1 s.val.2.2 :=
    (clean_support _ _ _ _).mp s.property
  have : Nonempty (Event (cube L 1)) :=
    ⟨⟨(L j j,j,j),(clean_support _ _ _ _).mpr rfl⟩⟩
  have b : Blocks (site (cube L 1)) (others (cube L 1)) (site (cube L 1)) := by
    refine ⟨?_,fun _ _ e => e,?_,fun _ t e => ⟨t,e.symm,rfl⟩⟩
    · intro i
      obtain ⟨k,hk⟩ := (l.row j).surjective i
      exact ⟨⟨(i,j,k),(clean_support _ _ _ _).mpr hk.symm⟩,rfl⟩
    · intro s t e
      exact (c s).trans ((congrArg (fun a : I × I => L a.1 a.2) e).trans (c t).symm)
  exact block_count (law_pos _) b m

theorem noisy_full (L : I → I → I) (h : Conference S) (h₀ : 0 < ε) (h₁ : ε ≤ 1)
    (i j k : I) : cube L (turn S ε) i j k ≠ 0 := by
  have hd : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hp : 0 < cube L (turn S ε) i j k ^ 2 := by
    rw [cube,turn_sq h h₀.le h₁]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h₁)
      (by unfold delta; split <;> norm_num)) (div_pos h₀ hd)
  intro e
  simp [e] at hp

theorem path_iff (l : Latin L) (h : Conference S) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) (m : ℕ) :
    Split (cube L (turn S ε)) m ↔ m = 0 ∨ (ε = 0 ∧ m + 1 ≤ Fintype.card I) := by
  rcases h₀.eq_or_lt with he|hp
  · rw [← he,turn_zero,clean_split l]
    have := Fintype.card_pos (α := I)
    exact ⟨fun q => .inr ⟨rfl,q⟩,fun q => q.elim (fun _ => by omega) And.right⟩
  rw [full_split (noisy_full L h hp h₁)]
  simp [hp.ne']

theorem path_same (l : Latin L) (h : Conference S) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) :
    grams (cube L (turn S ε)) = grams (cube L 1) ∧
    observations (cube L (turn S ε)) = observations (cube L 1) :=
  cube_same l (turn_orth h h₀ h₁)

/-- This is one family indexed by every real noise level in [0,1]. -/
theorem separated (n : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (T : ℝ → Tri I),
      Fintype.card I = 2^n ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      grams (T ε) = grams (T 0) ∧ observations (T ε) = observations (T 0) ∧
      ∀ m : ℕ, Split (T ε) m ↔ m = 0 ∨ (ε = 0 ∧ m + 1 ≤ 2^n) := by
  obtain ⟨I,f,d,S,hd,h⟩ := conference_exists n
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [hd]; positivity)
  obtain ⟨L,l⟩ := latin_exists I
  refine ⟨I,f,fun ε => cube L (turn S ε),hd,fun ε h₀ h₁ => ?_⟩
  simp only [turn_zero]
  exact ⟨(path_same l h h₀ h₁).1,(path_same l h h₀ h₁).2,fun m => by
    rw [path_iff l h h₀ h₁,hd]⟩

theorem separated64 :
    ∃ (I : Type) (_ : Fintype I) (T : ℝ → Tri I), Fintype.card I = 64 ∧
      (∀ m, Split (T 0) m ↔ m ≤ 63) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        grams (T ε) = grams (T 0) ∧ observations (T ε) = observations (T 0) ∧
        ∀ m, Split (T ε) m ↔ m = 0 := by
  obtain ⟨I,f,T,d,h⟩ := separated 6
  refine ⟨I,f,T,d,fun m => ?_,fun ε h₀ h₁ => ?_⟩
  · rw [(h 0 le_rfl zero_le_one).2.2 m]
    norm_num
    omega
  · obtain ⟨g,o,c⟩ := h ε h₀.le h₁
    exact ⟨g,o,fun m => by rw [c]; simp [h₀.ne']⟩

end
end Align
