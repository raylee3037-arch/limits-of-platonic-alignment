import Conditional
import LimitTest
import LocalOptima
import Readouts
import LawGap

/-! Entry point. Each direction has a constructive attainment proof earlier
in the import graph. The dimension test always uses the observation support. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
variable {S X Y : Type} [Fintype S] {p : S → ℝ}

/-- Actual support sizes, an average budget, and a worst-direction budget.
Both thresholds are attained by the same pair of local frames. -/
theorem pair_thresholds [Nonempty S] [Fintype X] [Fintype Y]
    (hp : ∀ s, 0 < p s) {x : S → X} {y : S → Y} (hx : Function.Surjective x)
    (hy : Function.Surjective y) (k : ℕ) (b : ℝ) :
    let T := cross p x y
    let fit := k+2 ≤ Fintype.card X ∧ k+2 ≤ Fintype.card Y
    (PairOK p x y (k+1) ((k+1:ℝ) * b) ↔
        fit ∧ (k+1:ℝ) * (1-b/2) ≤ ky T (k+1)) ∧
    (DirectionOK p x y (k+1) b ↔ fit ∧ 1-b/2 ≤ T.singularValues k) := by
  have l : k+1 ≤ finrank ℝ (view p x) ↔ k+2 ≤ Fintype.card X := by
    rw [← dim_view hp hx]
    omega
  have r : k+1 ≤ finrank ℝ (view p y) ↔ k+2 ≤ Fintype.card Y := by
    rw [← dim_view hp hy]
    omega
  dsimp only
  rw [pair_iff hp,directional_iff hp,l,r,pairFloor,Nat.cast_add,Nat.cast_one]
  simp only [and_assoc]
  constructor
  all_goals
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor <;> intro h <;> linarith only [h]

theorem spectral_windows {I : Type} [Fintype I] [Nonempty I] {V : I → Type}
    {v : ∀ i, S → V i} {m : ℕ} (hp : ∀ s, 0 < p s) (hd : Fits p v m) (hm : 0 < m) :
    let d := deficiency p v m
    (d ≤ starRisk p v m ∧ starRisk p v m ≤ 2*d) ∧
    (d ≤ scatterRisk p v m ∧ scatterRisk p v m ≤ 2*d) :=
  ⟨star_bracket hp hd hm,scatter_bracket hp hd hm⟩

/-- A numerical threshold, proved symbolically without enumerating the grid.
The first and second worlds have 729 columns in the underlying three-row grid. -/
theorem grid_729 :
    matched (firstWorld 5) (secondWorld 5) ∧
    pairThreshold (firstWorld 5) (6/731) ∧ pairThreshold (secondWorld 5) (6/731) ∧
    threshold (firstWorld 5) (6/731) ∧ threshold (secondWorld 5) (1+3/731) ∧
    Together (weight _) (obs (firstWorld 5)) 1 (3*(1/100)) ∧
    ¬ Together (weight _) (obs (secondWorld 5)) 1 3 := by
  obtain ⟨a,b,c,d,e⟩ := grid_separation 5
  have f : low 5 = 6/731 := by norm_num [low]
  have g : high 5 = 1+3/731 := by norm_num [high]
  rw [f] at b c d
  rw [g] at e
  refine ⟨a,b,c,d,e,(d _).1.mpr (by norm_num),?_⟩
  simpa only [mul_one] using mt (e 1).1.mp (by norm_num : ¬ (1:ℝ)+3/731 ≤ 1)

end
end Approx
