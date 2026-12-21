import Across
import Bank
import Cancellation
import FourPlanes
import Motion
import PublicSymbols
import Replica
import SourceSize
import Scaled
import Anonymous
import Ask
import Collision
import Five
import Hint
import Latin
import NoSpare
import PathRigidity
import Questions
import Replay
import Sharp
import Twin
import Calibration

/-! Import the whole library in one environment. An experiment on the
raw sample yields the same necessary and sufficient condition for all
allowed predictors containing the diagonal linear predictors. -/
namespace Relations
noncomputable section
open Approx Align
variable {Ω X Y A B : Type} [Fintype Ω] [Nonempty Ω] [Fintype A] [Fintype B]
    {p : Ω → ℝ} {x : Ω → X} {y : Ω → Y} {l : Ω → A} {r : Ω → B} {m : ℕ} {a b : ℝ}

theorem common_training_test (h : Sample p x y l r m a b) :
    ∃ q : Game (view p x) (view p y) m, Drawn l r a b q ∧
    (Universal q (optimum l r a b (· = @id (Fin m → ℝ))) ↔ ∃ t,Strict q t) ∧
    (∀ leg : Pred m → Prop, DiagAllowed leg →
      (Universal q (optimum l r a b leg) ↔ ∃ t,Strict q t)) := by
  obtain ⟨q,d⟩ := joint_sample_game h
  exact ⟨q,d,replay_identity h d,fun _ hleg => replay_rich h d hleg⟩

end
end Relations
