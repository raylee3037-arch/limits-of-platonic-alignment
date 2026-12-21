import StableOrbit
import Mathlib.Tactic.Linarith

/-! Eliminate a freely trained linear readout before taking limits. -/
namespace Stable
noncomputable section
open Align Platonic Set
open scoped InnerProductSpace Classical
variable {X S E : Type} [TopologicalSpace X] [Fintype S] {m : ℕ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem projection_loss {L : Submodule ℝ E} {y p : E} (hp : p ∈ L)
    (normal : ∀ u ∈ L, ⟪y - p,u⟫_ℝ = 0) (u : E) (hu : u ∈ L) :
    ‖y-u‖^2 = ‖y-p‖^2+‖p-u‖^2 := by
  calc
    _ = ‖y-p+(p-u)‖^2 := by rw [sub_add_sub_cancel]
    _ = _ := by rw [norm_add_sq_real, normal _ (L.sub_mem hp hu)]; ring

structure Head (X S E : Type) [TopologicalSpace X] [Fintype S] (m : ℕ)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  model : Model X S m
  allowed : X → Submodule ℝ E
  target : X → E
  fitted : X → E
  offset : X → ℝ
  fit : ∀ x ∈ model.D, fitted x ∈ allowed x
  normal : ∀ x ∈ model.D, ∀ u ∈ allowed x, ⟪target x - fitted x,u⟫_ℝ = 0
  score : ∀ x ∈ model.D, model.excess x = offset x + ‖target x - fitted x‖^2

def fullScore (A : Head X S E m) (x : X) (u : E) :=
  A.offset x + ‖A.target x-u‖^2

def actualClose (A : Head X S E m) (H : S → Vec m) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x ∈ A.model.D, ∀ u ∈ A.allowed x, fullScore A x u < δ →
      ∃ Q : Rotation m, dist (A.model.out x) (Q ∘ H) < ε

theorem profile_identity (A : Head X S E m) {x : X} (hx : x ∈ A.model.D)
    {u : E} (hu : u ∈ A.allowed x) :
    fullScore A x u = A.model.excess x + ‖A.fitted x-u‖^2 := by
  rw [A.score x hx,fullScore,projection_loss (A.fit x hx) (A.normal x hx) u hu,add_assoc]

theorem profile_le (A : Head X S E m) {x : X} (hx : x ∈ A.model.D)
    {u : E} (hu : u ∈ A.allowed x) : A.model.excess x ≤ fullScore A x u := by
  rw [profile_identity A hx hu]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem profile_hit (A : Head X S E m) {x : X} (hx : x ∈ A.model.D) :
    fullScore A x (A.fitted x) = A.model.excess x := (A.score x hx).symm

theorem readout_iff (A : Head X S E m) (H : S → Vec m) :
    actualClose A H ↔ closeTo A.model H := by
  constructor
  · intro h ε he
    obtain ⟨δ,hd,k⟩ := h ε he
    refine ⟨δ,hd,fun x hx c => k x hx _ (A.fit x hx) ?_⟩
    rwa [profile_hit A hx]
  intro h ε he
  obtain ⟨δ,hd,k⟩ := h ε he
  exact ⟨δ,hd,fun x hx _ hu c => k x hx ((profile_le A hx hu).trans_lt c)⟩

theorem readout_orbit (A : Head X S E m) (H : S → Vec m) :
    actualClose A H ↔ ∀ F ∈ copies A.model, gram F = gram H := by
  rw [readout_iff,close_iff]
  exact ⟨fun h F hf => rotated_gram (h F hf),fun h F hf => gram_rotation (h F hf)⟩

variable {I : Type} {Y Z : I → Type} [∀ i, TopologicalSpace (Y i)]
   [∀ i, NormedAddCommGroup (Z i)] [∀ i, InnerProductSpace ℝ (Z i)]

theorem readout_all [Nonempty I] (A : ∀ i, Head (Y i) S (Z i) m) :
    (∃ H, ∀ i, actualClose (A i) H) ↔ OneGram (fun i => copies (A i).model) := by
  rw [← stable_kernel (fun i => (A i).model)]
  simp only [commonLimit,readout_iff]

end
end Stable
