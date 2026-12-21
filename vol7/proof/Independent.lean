import Fitted
/-! The joint table of the phase and the private transcript is a product.
A score on this table splits into a phase mean and a residual. -/
namespace Suspension
noncomputable section
open Finset Align Approx
open scoped InnerProductSpace
variable {X R : Type} [Fintype X] [Fintype R] {m : ℕ}

def productMass (a : X → ℝ) (b : R → ℝ) (s : X × R) := a s.1*b s.2
def productPairs (P : X → X → ℝ) (J : R → R → ℝ) (s t : X × R) := P s.1 t.1*J s.2 t.2
def leftMean (b : R → ℝ) (f : X × R → ℝ) (x : X) := wt b (fun r => f (x,r))
def sliceCost (b : R → ℝ) (f : X × R → ℝ) (x : X) :=
  quad b (fun r => f (x,r)-leftMean b f x)
def paired (J : R → R → ℝ) (f g : R → ℝ) := ∑ r, ∑ s, J r s * f r * g s
def PSDtable (J : R → R → ℝ) := ∀ f, 0≤tableScore J f

theorem parallel_law {a : X → ℝ} {b : R → ℝ} {P : X → X → ℝ} {J : R → R → ℝ}
    (h : PositivePairs a P) (v : PositivePairs b J) :
    PositivePairs (productMass a b) (productPairs P J) := by
  refine ⟨fun x y => mul_nonneg (h.nn _ _) (v.nn _ _),?_,?_⟩
  · intro x y
    rw [productPairs,productPairs,h.sym x.1 y.1,v.sym x.2 y.2]
  · intro x
    simp only [productPairs,Fintype.sum_prod_type,← mul_sum,v.marginal,← sum_mul,
      h.marginal,productMass]

theorem first_sum (a : X → ℝ) (b : R → ℝ) (f : X × R → ℝ) :
    wt (productMass a b) f=wt a (leftMean b f) := by
  simp only [wt,productMass,Fintype.sum_prod_type,leftMean,mul_assoc,← mul_sum]

theorem first_square (a : X → ℝ) (b : R → ℝ) (f : X × R → ℝ) :
    quad (productMass a b) f=∑ x, a x * quad b (fun r => f (x,r)) := by
  simp only [quad,productMass,Fintype.sum_prod_type,mul_assoc,← mul_sum]

theorem shift_square (b : R → ℝ) (hb : ∑ r, b r=1) (f : R → ℝ) :
    quad b (fun r => f r-wt b f)=quad b f-(wt b f)^2 := by
  have e (r) : b r*(f r-wt b f)^2=b r*(f r)^2-(b r*f r)*(2*wt b f)+b r*(wt b f)^2 := by ring
  simp only [quad,e,sum_add_distrib,sum_sub_distrib,← sum_mul,hb]
  unfold wt
  ring

theorem score_lift (P : X → X → ℝ) (J : R → R → ℝ) (f : X × R → ℝ) :
    tableScore (productPairs P J) f =
      ∑ x, ∑ y, P x y * paired J (fun r => f (x,r)) (fun s => f (y,s)) := by
  simp only [tableScore,productPairs,Fintype.sum_prod_type,mul_assoc,paired,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

theorem sum_factor {a : X → ℝ} {P : X → X → ℝ}
    (h : PositivePairs a P) (f g : X → ℝ) :
    (∑ x, ∑ y, P x y*(f x+g y))=wt a f+wt a g := by
  simp only [mul_add,sum_add_distrib,← sum_mul,h.marginal,wt]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp_rw [h.sym _ y]
  rw [← sum_mul,h.marginal]

theorem centered_diagonal {b : R → ℝ} {J : R → R → ℝ}
    (h : PositivePairs b J) (hb : ∑ r, b r=1) (f : R → ℝ) :
    tableScore J (fun r => f r-wt b f)=tableScore J f-(wt b f)^2 := by
  let m := wt b f
  have e (x y) : J x y*(f x-m)*(f y-m)=J x y*f x*f y -
      J x y*(f x+f y)*m+J x y*m^2 := by ring
  have t : (∑ x, ∑ y, J x y)=1 := by simp only [h.marginal,hb]
  change tableScore J (fun r => f r-m)=tableScore J f-m^2
  simp only [tableScore,e,sum_add_distrib,sum_sub_distrib,← sum_mul,t,sum_factor h]
  change _-(wt b f+wt b f)*m+_=_
  unfold m
  ring

theorem record_variance {b : R → ℝ} {J : R → R → ℝ} {k : ℝ}
    (h : PositivePairs b J) (hb : ∑ r, b r=1) (cap : UpperAt b J k) (f : R → ℝ) :
    tableScore J f ≤ (wt b f)^2+k*(quad b f-(wt b f)^2) := by
  have nz : wt b (fun x => f x-wt b f)=0 := by
    conv_lhs => unfold wt
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hb,one_mul,sub_self]
  have v := cap _ nz
  rw [centered_diagonal h hb,shift_square b hb] at v
  linarith

theorem residual_cauchy {b : R → ℝ} {J : R → R → ℝ}
    (h : PositivePairs b J) (hb : ∑ r, b r=1) (psd : PSDtable J) (f g : R → ℝ) :
    (wt b f-wt b g)^2 ≤ tableScore J f+tableScore J g-2*paired J f g := by
  let u := fun r => f r-g r
  have k := psd (fun r => u r-wt b u)
  rw [centered_diagonal h hb] at k
  have e : wt b u=wt b f-wt b g := by simp [wt,u,mul_sub,sum_sub_distrib]
  have d (x y) : J x y*u x*u y=J x y*f x*f y+J x y*g x*g y-
      J x y*f x*g y-J y x*f y*g x := by rw [h.sym y x];unfold u;ring
  have z : tableScore J u=tableScore J f+tableScore J g-2*paired J f g := by
    simp only [tableScore,d,sum_sub_distrib,sum_add_distrib,paired]
    rw [sum_comm (f:=fun i j => J j i*f j*g i)]
    ring
  rw [z,e] at k
  linarith

theorem cross_upper {b : R → ℝ} {J : R → R → ℝ} {k : ℝ}
    (h : PositivePairs b J) (hb : ∑ r, b r=1) (psd : PSDtable J)
    (cap : UpperAt b J k) (f g : R → ℝ) :
    paired J f g ≤ wt b f*wt b g+
       k/2*((quad b f-(wt b f)^2)+(quad b g-(wt b g)^2)) := by
  linarith [residual_cauchy h hb psd f g,record_variance h hb cap f,record_variance h hb cap g]

theorem product_bound {a : X → ℝ} {b : R → ℝ} {P : X → X → ℝ} {J : R → R → ℝ} {k : ℝ}
    (h : PositivePairs a P) (v : PositivePairs b J) (hb : ∑ r, b r=1) (psd : PSDtable J)
    (cap : UpperAt b J k) (f : X × R → ℝ) :
    tableScore (productPairs P J) f ≤ tableScore P (leftMean b f)+
      k*(quad (productMass a b) f-quad a (leftMean b f)) := by
  let t := fun x => quad b (fun r => f (x,r))-(leftMean b f x)^2
  have z : wt a t=quad (productMass a b) f-quad a (leftMean b f) := by
    rw [first_square]
    simp only [wt,t,mul_sub,sum_sub_distrib,quad]
  rw [score_lift]
  calc
    _ ≤ ∑ x, ∑ y, (P x y*leftMean b f x*leftMean b f y+k/2*(P x y*(t x+t y))) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have u := mul_le_mul_of_nonneg_left
        (cross_upper v hb psd cap (fun r => f (i,r)) (fun r => f (j,r))) (h.nn i j)
      unfold t leftMean
      linarith
    _ = _ := by simp only [sum_add_distrib,← mul_sum,sum_factor h,z,tableScore];ring

end
end Suspension
