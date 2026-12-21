import Closure
import Joint

/-! Pointwise stability of all independently selected encoders. Finite S
makes the uniform metric equivalent to any full-support finite RMS norm. -/
namespace Stable
noncomputable section
open Align Platonic Set
open scoped Classical
variable {I S : Type} [Fintype S] {m : ℕ}

structure Model (X S : Type) [TopologicalSpace X] [Fintype S] (m : ℕ) where
  D : Set X
  tight : IsCompact (closure D)
  excess : X → ℝ
  score : Continuous excess
  nn : ∀ x ∈ D, 0 ≤ excess x
  low : ∀ δ : ℝ, 0 < δ → ∃ x ∈ D, excess x < δ
  out : X → S → Vec m
  output : Continuous out

variable {X : Type} [TopologicalSpace X]

def copies (A : Model X S m) := A.out '' ZeroSet A.D A.excess

def closeTo (A : Model X S m) (H : S → Vec m) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x ∈ A.D, A.excess x < δ → ∃ Q : Rotation m, dist (A.out x) (Q ∘ H) < ε

theorem copies_nonempty (A : Model X S m) : (copies A).Nonempty :=
  (zero_nonempty A.tight A.score A.nn A.low).image A.out

theorem copies_compact (A : Model X S m) : IsCompact (copies A) :=
  (A.tight.inter_right (isClosed_eq A.score continuous_const)).image A.output

omit [Fintype S] in
theorem base_member (H : S → Vec m) : (orbit H).Nonempty := ⟨H,rfl⟩

theorem orbit_threshold (F H : S → Vec m) (ε : ℝ) :
    Metric.infDist F (orbit H) < ε ↔ ∃ Q : Rotation m, dist F (Q ∘ H) < ε := by
  rw [Metric.infDist_lt_iff (base_member H)]
  constructor
  · rintro ⟨y,hy,e⟩
    obtain ⟨Q,hQ⟩ := gram_rotation (show gram y = gram H from hy)
    exact ⟨Q,(show y = Q ∘ H from funext hQ) ▸ e⟩
  rintro ⟨Q,e⟩
  exact ⟨_,rotated_gram (f := Q ∘ H) (g := H) ⟨Q,fun _ => rfl⟩,e⟩

theorem close_iff (A : Model X S m) (H : S → Vec m) :
    closeTo A H ↔ ∀ F ∈ copies A, Rotates F H := by
  let b := fun x => Metric.infDist (A.out x) (orbit H)
  have h : closeTo A H ↔ Small A.D A.excess b := by
    simp only [closeTo,Small,b,orbit_threshold]
  have cb : Continuous b := (Metric.continuous_infDist_pt (orbit H)).comp A.output
  rw [h,small_iff A.tight A.score cb A.nn]
  constructor
  · rintro g _ ⟨x,hx,rfl⟩
    have h0 : Metric.infDist (A.out x) (orbit H) = 0 :=
      le_antisymm (g x hx) Metric.infDist_nonneg
    have mem := ((orbit_closed H).mem_iff_infDist_zero (base_member H)).mpr h0
    exact gram_rotation mem
  intro g x hx
  have mem : A.out x ∈ orbit H := rotated_gram (g _ ⟨x,hx,rfl⟩)
  exact (Metric.infDist_zero_of_mem mem).le

variable {Y : I → Type} [∀ i, TopologicalSpace (Y i)]
def commonLimit (A : ∀ i, Model (Y i) S m) :=
  ∃ H : S → Vec m, ∀ i, closeTo (A i) H

theorem stable_kernel [Nonempty I] (A : ∀ i, Model (Y i) S m) :
    commonLimit A ↔ OneGram (fun i => copies (A i)) := by
  rw [← common_iff (fun i => copies_nonempty (A i))]
  simp only [commonLimit,OneTarget,close_iff]

theorem stable_independent [Nontrivial I] (A : ∀ i, Model (Y i) S m) :
    commonLimit A ↔ AllTuples (fun i => copies (A i)) :=
  (stable_kernel A).trans (independent_iff (fun i => copies_nonempty (A i))).symm

theorem stable_pairs [Nontrivial I] (A : ∀ i, Model (Y i) S m) :
    commonLimit A ↔ Pairs (fun i => copies (A i)) :=
  (stable_kernel A).trans (pair_iff (fun i => copies_nonempty (A i))).symm

end
end Stable
