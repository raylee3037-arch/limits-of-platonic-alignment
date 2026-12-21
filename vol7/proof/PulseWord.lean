import ResetGate

/-! Low-state resampling with the permitted extra triple. The four
physical operations act on functions by conditional averages. -/
namespace Suspension
noncomputable section

inductive Bay where
  | A | B | C | D

inductive Stroke where
  | hold | ab | ac | bc | joint

open Bay Stroke

def mate : Stroke → Bay → Bay
  | ab, A => B
  | ab, B => A
  | ac, A => C
  | ac, C => A
  | bc, B => C
  | bc, C => B
  | joint, A => D
  | joint, D => A
  | joint, B => C
  | joint, C => B
  | _, x => x

def hit (m : Stroke) (g : Bay → ℝ) (x : Bay) : ℝ := (g x+g (mate m x))/2

def openWord (g : Bay → ℝ) : List Stroke → Bay → ℝ
  | [] => g
  | m::t => hit m (openWord g t)

def residualCone (g : Bay → ℝ) :=
  g A+g B+g C+g D=0 ∧ 0<g D ∧ -g D<g A ∧ -g D≤g B ∧ -g D≤g C

theorem cone_step {g : Bay → ℝ} (w : residualCone g) (m : Stroke) :
    residualCone (hit m g) := by
  obtain ⟨l,h,a,b,c⟩ := w
  cases m <;> simp only [residualCone,hit,mate] <;> constructor <;>
    first | linarith | (refine ⟨?_,?_,?_,?_⟩ <;> linarith)

def gateTest (x : Bay) : ℝ := match x with
  | D => 3
  | _ => -1

theorem cone_word (ms : List Stroke) : residualCone (openWord gateTest ms) := by
  induction ms with
  | nil => norm_num [residualCone,openWord,gateTest]
  | cons m t ih => exact cone_step ih m

theorem finite_word_fails (ms : List Stroke) :
    0 < openWord gateTest ms D ∧
    openWord gateTest ms D ≠ (gateTest A+gateTest B+gateTest C+gateTest D)/4 := by
  have h := (cone_word ms).2.1
  exact ⟨h,by norm_num [gateTest] at ⊢;exact ne_of_gt h⟩

def lowMean (g : Bay → ℝ) := (g A+g B+g C+g D)/4

/-- The bit is available for one decision. It selects the rule for
the second hit, and the last operation ignores it completely. -/
def followMark (k : Bool) (x : Bay) : Stroke :=
  match x with
  | A => if k then ab else joint
  | D => joint
  | _ => if k then ab else bc

def firstMark (k : Bool) (x : Bay) : Stroke :=
  if k then joint else match x with
  | C => ac
  | D => joint
  | _ => ab

def feedbackWord (k : Bool) (g : Bay → ℝ) (x : Bay) :=
  hit (firstMark k x) (fun y => hit (followMark k y) (hit ac g) y) x

def permittedMark (k : Bool) (x : Bay) : Prop :=
  match x with
  | A => True
  | D => k=true
  | _ => k=false

theorem three_refresh (k : Bool) (x : Bay) (g : Bay → ℝ)
    (allowed : permittedMark k x) : feedbackWord k g x=lowMean g := by
  cases k <;> cases x <;>
    simp [permittedMark,feedbackWord,firstMark,followMark,hit,mate,lowMean] at allowed ⊢ <;> ring

theorem wrong_mark_fails :
    hit joint (fun y => hit (followMark false y) (hit ac gateTest) y) D ≠
    lowMean gateTest := by
  norm_num [lowMean,hit,mate,followMark,gateTest]

/-- If the initial low is D, reaching B or C with probability 1/2
saturates the two remaining-step bounds. a is the probability of A
after one move. z and q are chances to enter B or C from A on the
last and the penultimate move, respectively. -/
theorem d_forces_moves {a z q c d : ℝ}
    (an : 0≤a) (abnd : a≤1/2) (zb : z≤1/2) (qb : q≤1/2)
    (viaA : c≤q+(1-q)*z) (viaD : d≤z/2)
    (reach : 1/2≤a*c+(1-a)*d) :
    a=1/2 ∧ z=1/2 ∧ q=1/2 := by
  have high : c≤1/2+q/2 := by
    linarith [mul_nonneg (show 0≤1-q by linarith) (sub_nonneg.mpr zb)]
  have c1 : c≤3/4 := by linarith
  have d1 : d≤1/4 := by linarith
  have r : a=1/2 := by
    linarith [mul_le_mul_of_nonneg_left c1 an,
      mul_le_mul_of_nonneg_left d1 (show 0≤1-a by linarith)]
  rw [r] at reach
  exact ⟨r,by linarith,by linarith⟩

/-- A B/C start must instead spend the whole second opportunity from A
on D. There is no last-step exit to D from A when z is saturated. -/
theorem n_forces_moves {a j z : ℝ}
    (an : 0≤a) (abnd : a≤1/2) (jb : j≤1/2) (zn : z=1/2)
    (reach : 1/4≤a*j+(1/2-z)) : a=1/2 ∧ j=1/2 := by
  have r : a=1/2 := by linarith [mul_le_mul_of_nonneg_left jb an]
  rw [r] at reach
  exact ⟨r,by linarith⟩

theorem feedback_conflict {q j : ℝ} (d : q=1/2) (n : j=1/2)
    (same : q+j≤1/2) : False := by linarith

end
end Suspension
