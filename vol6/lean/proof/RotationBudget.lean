import AdamStep
import RemainingRate
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.UnitaryGroup

/-! Four equally weighted 3 by 3 encoder blocks. The Euclidean coordinate
scaling by 1/2 implements their root mean squared Frobenius distance. -/
namespace Stable
noncomputable section
open Finset Metric

abbrev BlockEntry := Fin 4 × Fin 3 × Fin 3
abbrev EncoderPoint := EuclideanSpace ℝ BlockEntry

def encoderRMS (a : BlockEntry → ℝ) : EncoderPoint :=
  WithLp.toLp 2 (fun i => a i / 2)

def sharedOrthogonal (q : ℝ) : Set EncoderPoint :=
  {z | ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
    z = encoderRMS (fun i => Real.sqrt q * Q i.2.1 i.2.2)}

theorem shared_orthogonal_nonempty (q : ℝ) : (sharedOrthogonal q).Nonempty :=
  ⟨_, 1, (Matrix.orthogonalGroup (Fin 3) ℝ).one_mem, rfl⟩

def orbitDefect (q : ℝ) (a : BlockEntry → ℝ) :=
  (infDist (encoderRMS a) (sharedOrthogonal q))^2 / (3*q)

/-- Each entry uses its own arbitrary gradient history. The head and its
updates need not be specified. There is no weight decay or external jump. -/
structure AdamEncoder (A : ℕ → BlockEntry → ℝ) (α : ℕ → ℝ)
    (g : BlockEntry → ℕ → ℝ) (ε : ℝ) : Prop where
  stabilizer : 0 < ε
  rate : ∀ i, 0 ≤ α i
  update : ∀ i j, A (i+1) j = A i j - α i * adamDirection (g j) ε i

variable {A : ℕ → BlockEntry → ℝ} {α : ℕ → ℝ} {g : BlockEntry → ℕ → ℝ}
  {ε q : ℝ} {t : ℕ}

theorem encoder_rms_dist_sq (a b : BlockEntry → ℝ) :
    dist (encoderRMS a) (encoderRMS b) ^ 2 =
      ∑ j : BlockEntry, (a j / 2 - b j / 2)^2 := by
  rw [dist_eq_norm_sub, EuclideanSpace.real_norm_sq_eq]
  rfl

theorem encoder_block_rms (a b : BlockEntry → ℝ) :
    dist (encoderRMS a) (encoderRMS b) ^ 2 =
      (∑ j : BlockEntry, (a j - b j)^2) / 4 := by
  rw [encoder_rms_dist_sq, Finset.sum_div]
  exact sum_congr rfl (fun _ _ => by ring)

theorem adam_encoder_step (run : AdamEncoder A α g ε) (i : ℕ) :
    dist (encoderRMS (A i)) (encoderRMS (A (i+1))) ≤ 21.9 * α i := by
  have ha := run.rate i
  apply le_of_sq_le_sq _ (by positivity)
  rw [encoder_rms_dist_sq]
  calc
    _ ≤ ∑ _j : BlockEntry, (7.3 * α i / 2)^2 := by
      apply sum_le_sum
      intro j _
      rw [run.update, show A i j / 2 - (A i j - α i * adamDirection (g j) ε i) / 2 =
        α i * adamDirection (g j) ε i / 2 by ring]
      apply sq_le_sq.mpr
      rw [abs_div, abs_mul, abs_of_nonneg ha, abs_of_pos (by norm_num : (0:ℝ) < 2),
        abs_of_nonneg (by positivity : 0 ≤ 7.3 * α i / 2)]
      linarith only [mul_le_mul_of_nonneg_left
        (adam_direction_bound (g j) run.stabilizer i) ha]
    _ = (21.9 * α i)^2 := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      norm_num [BlockEntry, Fintype.card_prod]
      ring

/-- The finite-horizon inequality of the epilogue, with no summability premise. -/
theorem adam_encoder_distance (run : AdamEncoder A α g ε) (P : Set EncoderPoint)
    (t n : ℕ) : infDist (encoderRMS (A t)) P - 21.9 * rateSpent α t n ≤
      infDist (encoderRMS (A (t+n))) P := by
  exact sub_le_iff_le_add.mpr (rate_needed_to_hit (x := fun i => encoderRMS (A i))
    (t := t) (n := n) (S := P) (adam_encoder_step run) le_rfl)

/-- The general remaining-rate test, specialized to the actual update. -/
theorem adam_encoder_no_hit (run : AdamEncoder A α g ε)
    (hs : Summable (fun i => α (t+i))) {P : Set EncoderPoint}
    (short : 21.9 * (∑' i, α (t+i)) < infDist (encoderRMS (A t)) P) :
    ∀ n, encoderRMS (A (t+n)) ∉ P :=
  remaining_rate_no_hit (x := fun i => encoderRMS (A i))
    (adam_encoder_step run) (by norm_num) run.rate hs short

theorem far_orbit_radius {a : BlockEntry → ℝ} (ql : 0.98443 ≤ q)
    (far : 0.5 ≤ orbitDefect q a) :
    1.21517 < infDist (encoderRMS a) (sharedOrthogonal q) := by
  have h := (le_div_iff₀ (show 0 < 3*q by linarith)).mp far
  have nn : 0 ≤ infDist (encoderRMS a) (sharedOrthogonal q) := infDist_nonneg
  by_contra! bad
  nlinarith only [h, ql, nn, bad]

theorem near_orbit_radius {a : BlockEntry → ℝ} (ql : 0.98443 ≤ q) (qu : q ≤ 0.98444)
    (near : orbitDefect q a ≤ 0.004) :
    infDist (encoderRMS a) (sharedOrthogonal q) < 0.10869 := by
  have h := (div_le_iff₀ (show 0 < 3*q by linarith)).mp near
  by_contra! bad
  nlinarith only [h, qu, bad]

/-- Strict separation for every finite prefix, even if loss rises in between. -/
theorem adam_orbit_prefix (run : AdamEncoder A α g ε)
    (ql : 0.98443 ≤ q) (qu : q ≤ 0.98444) (far : 0.5 ≤ orbitDefect q (A t))
    {N : ℕ} (budget : rateSpent α t N ≤ 0.05052) :
    ∀ n ≤ N, 0.004 < orbitDefect q (A (t+n)) := by
  have gap : 0.10869 + 21.9 * rateSpent α t N <
      infDist (encoderRMS (A t)) (sharedOrthogonal q) := by
    linarith only [budget, far_orbit_radius ql far]
  intro n hn
  have h := rate_prefix_exclusion (x := fun i => encoderRMS (A i))
    (adam_encoder_step run) (by norm_num) run.rate gap n hn
  exact lt_of_not_ge fun near => h.not_ge (near_orbit_radius ql qu near).le

theorem adam_orbit_tail (run : AdamEncoder A α g ε)
    (ql : 0.98443 ≤ q) (qu : q ≤ 0.98444) (far : 0.5 ≤ orbitDefect q (A t))
    (hs : Summable (fun i => α (t+i))) (budget : (∑' i, α (t+i)) ≤ 0.05052) :
    ∀ n, 0.004 < orbitDefect q (A (t+n)) :=
  fun n => adam_orbit_prefix run ql qu far
    ((rate_spent_le_tail run.rate hs n).trans budget) n le_rfl

/-- The loss transfer is the separate population estimate (Theorem D of
the masking addendum) supplied here as an explicit hypothesis. -/
theorem adam_loss_prefix (run : AdamEncoder A α g ε)
    (ql : 0.98443 ≤ q) (qu : q ≤ 0.98444) (far : 0.5 ≤ orbitDefect q (A t))
    {N : ℕ} (budget : rateSpent α t N ≤ 0.05052)
    {H : ℕ → ℝ} (transfer : ∀ i, H i ≤ 0.001 → orbitDefect q (A i) ≤ 4 * H i) :
    ∀ n ≤ N, 0.001 < H (t+n) := by
  intro n hn
  exact lt_of_not_ge fun hit => by
    linarith only [hit, transfer _ hit, adam_orbit_prefix run ql qu far budget n hn]

theorem adam_loss_tail (run : AdamEncoder A α g ε)
    (ql : 0.98443 ≤ q) (qu : q ≤ 0.98444) (far : 0.5 ≤ orbitDefect q (A t))
    (hs : Summable (fun i => α (t+i))) (budget : (∑' i, α (t+i)) ≤ 0.05052)
    {H : ℕ → ℝ} (transfer : ∀ i, H i ≤ 0.001 → orbitDefect q (A i) ≤ 4 * H i) :
    ∀ n, 0.001 < H (t+n) :=
  fun n => adam_loss_prefix run ql qu far
    ((rate_spent_le_tail run.rate hs n).trans budget) transfer n le_rfl

/-- Constant-rate example. Only these 25,260 rates are constrained. -/
theorem adam_fixed_window (run : AdamEncoder A α g ε)
    (ql : 0.98443 ≤ q) (qu : q ≤ 0.98444) (far : 0.5 ≤ orbitDefect q (A t))
    (rates : ∀ i < 25260, α (t+i) = 0.000002) :
    ∀ n ≤ 25260, 0.004 < orbitDefect q (A (t+n)) := by
  apply adam_orbit_prefix run ql qu far
  have e : rateSpent α t 25260 = ∑ _i ∈ range 25260, (0.000002 : ℝ) :=
    sum_congr rfl (fun i hi => rates i (mem_range.mp hi))
  rw [e, sum_const, card_range, nsmul_eq_mul]
  norm_num

end
end Stable
