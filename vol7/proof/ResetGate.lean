import MaskCover
/-! Distinguish a physical reset on a set of wires from a training
label. In the carried world a change of the low-11 event costs at least
three physical coordinates. -/
namespace Suspension
noncomputable section
open Finset Real

def differs (x y : Bool) : ℕ := if x=y then 0 else 1
def repairCount (c a b i j u v k l : Bool) :=
  differs a u + differs b v + differs (a ^^ b) (u ^^ v) +
  differs i k + differs j l + differs ((i ^^ j) ^^ (c && a && b)) ((k ^^ l) ^^ (c && u && v))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem two_wire_invariant : ∀ a b i j u v k l : Bool,
    repairCount true a b i j u v k l ≤ 2 → (a && b)=(u && v) := by
  decide

theorem repair_threshold :
    repairCount true false false false false true true false false=3 ∧
    repairCount false false false false false true true false false=2 := by
  decide

theorem triple_bijection (a b i j : Bool) :
    ((!a) ^^ (!b))=(a ^^ b) ∧
    (((i ^^ j) ^^ (a && b)) ^^ ((i ^^ j) ^^ ((!a) && (!b))))=(!(a ^^ b)) := by
  cases a <;> cases b <;> cases i <;> cases j <;> decide

theorem matching_witness :
    let a : ℝ := 1
    let b : ℝ := -3
    let c : ℝ := -3
    let d : ℝ := 5
    a+b+c+d=0 ∧ a^2+b^2+c^2+d^2=44 ∧
    ((a-d)^2+(b-c)^2)/2=8 ∧ (a-b)^2/2=8 ∧ (a-c)^2/2=8 := by
  norm_num

theorem reset_gap_low {a b c d : ℝ} (center : a+b+c+d=0) :
    4*(a^2+b^2+c^2+d^2) ≤
      5*((a-d)^2+(b-c)^2)+3*((a-b)^2+(a-c)^2) := by
  have eq : d= -a-b-c := by linarith
  rw [eq]
  linarith [sq_nonneg (6*a+b+c),sq_nonneg (b-c)]

theorem activation_lower {h l : ℝ} (hi : 1/8 ≤ 2*h/3) (lo : 1/8 ≤ 2*l/11) :
    7/8 ≤ h+l := by linarith

theorem four_types_fail {h l : ℝ} (hi : 1/8 ≤ h/2) (lo : 1/8 ≤ 9*l/58)
    (budget : h+l ≤ 1) : False := by linarith

theorem balanced_rare {R : Type} [Fintype R] (μ v : R → ℝ) (nn : ∀ r,0≤μ r)
    (mass : ∑ r,μ r=1) (lo : ∀ r,-1≤v r) (hi : ∀ r,v r≤1)
    (hidden : 3/32≤1-∑ r,μ r*(v r)^2) :
    3/32*log 2 ≤ ∑ r,μ r*binEntropy ((1+v r)/2) :=
  (mul_le_mul_of_nonneg_right hidden (by positivity)).trans (posterior_entropy μ v nn mass lo hi)

end
end Suspension
