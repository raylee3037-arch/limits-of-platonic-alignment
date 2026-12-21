import Design
import Link
import Mathlib.Algebra.BigOperators.Fin

namespace Suspension
noncomputable section
open Finset Platonic

def classValue (d : Fin 3) : ℝ := if d=0 then 2 else -1
def classSignal (u : Digit) := classValue (pairCell false 0 u)

theorem class_numbers : (∑ u, classSignal u)=0 ∧ (∑ u, classSignal u^2)=12 := by
  norm_num [Fin.sum_univ_succ,classSignal,classValue,pairCell,pivot]

theorem class_conditional (r : Public) :
    (∑ u, designPost false r u * classSignal u) = classValue r.2 := by
  have e (u : Digit) : designPost false r u * classSignal u =
      designPost false r u * classValue r.2 := by
    unfold designPost
    split
    next h =>
      have v : pairCell false 0 u=r.2 := h
      rw [classSignal,v]
    next => simp
  simp_rw [e,← sum_mul,design_row,one_mul]

theorem class_energy : Energy designMass (designPost false) classSignal = 2 := by
  unfold Energy
  simp only [class_conditional,designMass,Fintype.sum_prod_type]
  have eq : (∑ u : Fin 3, (1/30)*(classValue u)^2)=1/5 := by
    norm_num [Fin.sum_univ_succ,classValue]
  simp only [eq,sum_const,card_univ,nsmul_eq_mul]
  norm_num

theorem fixed_fails : ¬SafeScore designMass (designPost false) (3/4) (3/8) := by
  rintro ⟨z,cap,h⟩
  have t := cap classSignal class_numbers.1
  rw [class_energy,class_numbers.2,Fintype.card_fin] at t
  norm_num at t
  linarith

def designJoint (t : Bool) (u : Digit) (r : Public) :=
  (1/5:ℝ)*designPost t r u

theorem design_reverse (t : Bool) (u : Digit) : ∑ r, designJoint t u r=1 := by
  simp only [designJoint,designPost,Fintype.sum_prod_type,← mul_sum]
  simp
  norm_num

theorem design_equivalence {t : Bool} {z : ℝ} (hz : 0≤z) :
    Below designMass (designPost t) z ↔
      RecordCap designMass (renew (fun _ : Digit => (6:ℝ)⁻¹) designMass (designJoint t) (3/4)) (3/4*z) := by
  have e (u : Digit) (r : Public) : designMass r*designPost t r u =
      (Fintype.card Digit:ℝ)⁻¹*designJoint t u r := by
    norm_num [designJoint,designMass]
    ring
  have h := uniform_record_iff (by norm_num : 0<(Fintype.card Digit:ℝ))
    (by intro r;norm_num [designMass]) (by norm_num : (0:ℝ)<3/4) hz
    e (design_row t) (design_reverse t)
  simpa using h

theorem sixty_contrast {m : ℕ} {X : Type} [Fintype X] {t : Bool}
    {d : Native X m} {H : Fin m ↪ Fin d.n} {κ : ℝ}
    (best : Lead designMass (renew (fun _ : Digit => (6:ℝ)⁻¹) designMass (designJoint t) (3/4)) κ)
    (spec : Plane d H (3/8) κ) :
    OnPlane d H ↔ t=true := by
  rw [OnPlane,optimizer_iff spec]
  constructor
  · intro h
    cases t
    · have u : 0≤κ/(3/4) := div_nonneg best.1 (by norm_num)
      have e := design_equivalence (t:=false) u
      rw [mul_div_cancel₀ _ (by norm_num : (3/4:ℝ)≠0)] at e
      exact False.elim (fixed_fails ⟨_,e.mpr best.2.1,by linarith⟩)
    rfl
  intro r
  subst t
  have b : Below designMass (designPost true) (2/5) :=
    fun f e => (isotropic_energy design_moment f e).le
  have a := (design_equivalence (t:=true) (z:=2/5) (by norm_num)).mp b
  exact lt_of_le_of_lt (best.2.2 _ a) (by norm_num)

end
end Suspension
