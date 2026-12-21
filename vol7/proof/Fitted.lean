import Population
import Channels

/-! Direct verification with the original whitened positive-pair loss.
No eigenbasis or gap argument is supplied as part of the data here. -/
namespace Suspension
noncomputable section
open Align Approx Finset
open scoped InnerProductSpace
variable {X : Type} [Fintype X] {m : ℕ}

def FitsLoss (p : X → ℝ) (J : X → X → ℝ) (f : X → Vec m) :=
  White p f ∧ ∀ g : X → Vec m, White p g → positiveCost J f ≤ positiveCost J g

def atCol (f : X → Vec m) (i : Fin m) : X → ℝ := fun x => f x i
def jointGain (J : X → X → ℝ) (f : X → Vec m) :=
  ∑ j, tableScore J (atCol f j)

theorem white_scalar {p : X → ℝ} {f : X → Vec m} (hf : White p f) (i : Fin m) :
    wt p (atCol f i)=0 ∧ quad p (atCol f i)=1 := by
  exact ⟨hf.1 i, by simpa only [quad,atCol,sq,ite_true] using hf.2 i i⟩

theorem loss_versus_gain {p : X → ℝ} {J : X → X → ℝ} {f : X → Vec m}
    (law : PositivePairs p J) (hw : White p f) :
    positiveCost J f=2*m-2*jointGain J f := by
  have r : ∑ x, ∑ y, J x y * ‖f x‖^2 = m := by
    simp only [← sum_mul,law.marginal,col_energy hw]
  have s : ∑ x, ∑ y, J x y * ‖f y‖^2 = m := by
    rw [sum_comm]
    exact Eq.trans (sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [law.sym b a]) r
  have c : ∑ x, ∑ y, J x y * ⟪f x,f y⟫_ℝ = jointGain J f := by
    simp only [jointGain,tableScore,atCol,inner_coords,mul_sum,mul_assoc]
    symm
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  unfold positiveCost
  simp only [norm_sub_sq_real,mul_add,mul_sub,mul_left_comm (J _ _) 2,sum_sub_distrib,
    sum_add_distrib,← mul_sum,r,s,c]
  ring

def UpperAt (p : X → ℝ) (J : X → X → ℝ) (z : ℝ) :=
  ∀ f, wt p f=0 → tableScore J f ≤ z*quad p f

def Reaches (p : X → ℝ) (J : X → X → ℝ) (z : ℝ) (f : X → Vec m) :=
  White p f ∧ ∀ i, tableScore J (atCol f i)=z

theorem gain_cap {p : X → ℝ} {J : X → X → ℝ} {z : ℝ}
    (h : UpperAt p J z) {f : X → Vec m} (hf : White p f) :
    jointGain J f ≤ m*z := by
  have u (i) : tableScore J (atCol f i) ≤ z := by
    simpa only [(white_scalar hf i).2,mul_one] using h _ (white_scalar hf i).1
  simpa [jointGain] using (sum_le_sum (s:=univ) fun i _ => u i)

theorem best_iff_reaches {p : X → ℝ} {J : X → X → ℝ} {z : ℝ}
    (law : PositivePairs p J) (upper : UpperAt p J z) {h : X → Vec m}
    (att : Reaches p J z h) (f : X → Vec m) :
    FitsLoss p J f ↔ Reaches p J z f := by
  have score {u : X → Vec m} (r : Reaches p J z u) : jointGain J u=m*z := by
    simp [jointGain,r.2]
  constructor
  · rintro ⟨wh,best⟩
    have e := best h att.1
    rw [loss_versus_gain law wh,loss_versus_gain law att.1,score att] at e
    have t : ∑ i, (z-tableScore J (atCol f i))=0 := by
      rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      change m*z-jointGain J f=0
      linarith [gain_cap upper wh]
    have u (i) : 0≤z-tableScore J (atCol f i) := by
      have a := upper _ (white_scalar wh i).1
      rw [(white_scalar wh i).2,mul_one] at a
      exact sub_nonneg.mpr a
    exact ⟨wh,fun i => (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      fun j _ => u j).mp t i (mem_univ _))).symm⟩
  · intro r
    refine ⟨r.1,fun g wg => ?_⟩
    rw [loss_versus_gain law r.1,loss_versus_gain law wg,score r]
    linarith [gain_cap upper wg]

theorem white_representation {p : X → ℝ} {H f : X → Vec m}
    (wh : White p H) (wf : White p f)
    (rep : ∀ j, ∃ u, ∀ x, f x j=⟪H x,u⟫_ℝ) :
    Platonic.Rotates f H := by
  choose u hu using rep
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  have h (i j) : ⟪u i,u j⟫_ℝ=⟪e i,e j⟫_ℝ := by
    rw [← project_cov wh,orthonormal_iff_ite.mp e.orthonormal]
    simp_rw [← hu]
    exact wf.2 _ _
  obtain ⟨Q,hQ⟩ := (rotation_iff_gram u e).mpr h
  refine ⟨Q.symm,fun x => ?_⟩
  ext j
  rw [hu,hQ,← EuclideanSpace.inner_basisFun_real (Fin m) (Q.symm (H x)) j,
    Q.symm.inner_map_eq_flip]
  rfl

end
end Suspension
