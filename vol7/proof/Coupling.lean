import ClockSix
/-! A device that participates in the predictive dynamics.
The joint pair law has a common two-frame and a local centered residual.
Compute the native squared loss using its actual probability table. -/
namespace Suspension
noncomputable section
open Finset Align Approx Platonic
open scoped InnerProductSpace
variable {X : Type} [Fintype X] {p : X → ℝ} {H : X → Vec 2} {d : X → ℝ}

def coupledPairs (p : X → ℝ) (H : X → Vec 2) (d : X → ℝ) (l k a : ℝ) :=
  fun x y => phasePairs p H l x y +
    p x*p y*(k*d x*d y + a*(H x 0*d y + d x*H y 0))

theorem coupled_valid (hw : White p H) (one : ∑ x, p x=1)
    (cen : wt p d=0) {l k a : ℝ}
    (nn : ∀ x y, 0≤coupledPairs p H d l k a x y) :
    PositivePairs p (coupledPairs p H d l k a) := by
  refine ⟨nn,fun x y => ?_,fun x => ?_⟩
  · simp only [coupledPairs,phasePairs,real_inner_comm (H y) (H x)]
    ring
  have e (y) : coupledPairs p H d l k a x y =
      p x*p y + p x*l*(p y*⟪H y,H x⟫_ℝ) +
      (p x*(k*d x+a*H x 0))*(p y*d y) +
      (p x*a*d x)*(p y*H y 0) := by
    rw [coupledPairs,phasePairs,real_inner_comm]
    ring
  unfold wt at cen
  simp only [e,sum_add_distrib,← mul_sum,one,project_mean hw,cen,hw.1,
    mul_zero,add_zero,mul_one]

theorem mixed_score (p : X → ℝ) (H : X → Vec 2) (d : X → ℝ) (l k a : ℝ)
    (f : X → ℝ) :
    tableScore (coupledPairs p H d l k a) f =
        tableScore (phasePairs p H l) f + k * (jointInner p f d)^2
        + 2*a*jointInner p f (atCol H 0) * jointInner p f d := by
  have e (x y) : coupledPairs p H d l k a x y*f x*f y =
      phasePairs p H l x y*f x*f y +
      k * (p x*f x*d x * (p y*f y*d y)) +
      a * (p x*f x*atCol H 0 x * (p y*f y*d y)) +
      a * (p x*f x*d x * (p y*f y*atCol H 0 y)) := by
    rw [coupledPairs]
    simp only [atCol]
    ring
  simp only [tableScore,e,sum_add_distrib,← mul_sum,← sum_mul,jointInner]
  ring

theorem two_phase_score (p : X → ℝ) (H : X → Vec 2) (l : ℝ) (f : X → ℝ)
    (cen : wt p f=0) :
    tableScore (phasePairs p H l) f =
       l*((jointInner p f (atCol H 0))^2+(jointInner p f (atCol H 1))^2) := by
  rw [centered_score _ _ _ _ cen,inner_coords]
  have e (i : Fin 2) : corrVec p H f i=jointInner p f (atCol H i) := by
    rw [← EuclideanSpace.inner_basisFun_real,corr_proj]
    simp only [EuclideanSpace.inner_basisFun_real,jointInner,atCol]
  simp [Fin.sum_univ_succ,e,sq]

theorem ji_self (p f : X → ℝ) : jointInner p f f=quad p f := by
  simp [quad,jointInner,sq,mul_assoc]

theorem ji_lin (p f d g : X → ℝ) (s t : ℝ) :
    jointInner p (fun x => s*(f x+t*d x)) g =
      s*(jointInner p f g+t*jointInner p d g) := by
  have e (x) : p x * (s*(f x+t*d x))*g x =
      s*(p x*f x*g x+t*(p x*d x*g x)) := by ring
  simp only [jointInner,e,← mul_sum,sum_add_distrib]

theorem ji_comm (p f g : X → ℝ) : jointInner p f g=jointInner p g f := by
  unfold jointInner
  exact sum_congr rfl fun _ _ => by ring

theorem ji_white (hw : White p H) (i j : Fin 2) :
    jointInner p (atCol H i) (atCol H j)=if i=j then 1 else 0 := by
  simpa only [jointInner,atCol,mul_assoc] using hw.2 i j

def leanToward (H : X → Vec 2) (d : X → ℝ) (s t : ℝ) :=
  fun x => WithLp.toLp 2 (fun i : Fin 2 =>
    if i=0 then s*(H x 0+t*d x) else H x 1)

omit [Fintype X] in
theorem lean_zero (H : X → Vec 2) (d : X → ℝ) (s t : ℝ) :
    atCol (leanToward H d s t) 0 = fun x => s*(atCol H 0 x+t*d x) := by
  rfl

omit [Fintype X] in
theorem lean_one (H : X → Vec 2) (d : X → ℝ) (s t : ℝ) :
    atCol (leanToward H d s t) 1 = atCol H 1 := by
  rfl

theorem lean_white (hw : White p H) (cen : wt p d=0)
    (ort : ∀ i, jointInner p d (atCol H i)=0) {s t : ℝ}
    (u : s^2*(1+t^2*quad p d)=1) :
    White p (leanToward H d s t) := by
  let f := leanToward H d s t
  constructor
  · intro i
    change wt p (atCol f i)=0
    fin_cases i
    · have e (x) : p x * (s*(atCol H 0 x+t*d x)) =
          s*(p x*atCol H 0 x+t*(p x*d x)) := by ring
      change wt p (atCol (leanToward H d s t) 0)=0
      rw [lean_zero]
      have hx := (white_scalar hw 0).1
      unfold wt at hx cen ⊢
      simp only [e,← mul_sum,sum_add_distrib,hx,cen,mul_zero,add_zero]
    · exact (congrArg (wt p) (lean_one H d s t)).trans (white_scalar hw 1).1
  intro i j
  have eq (v w : Fin 2) : (∑ x, p x*(f x v*f x w)) =
      jointInner p (atCol f v) (atCol f w) := by simp only [jointInner,atCol,mul_assoc]
  rw [eq]
  have p0 : jointInner p (atCol f 0) (atCol f 0)=1 := by
    dsimp only [f]
    let r := fun x => s*(atCol H 0 x+t*d x)
    have q1 := ji_lin p (atCol H 0) d (atCol H 0) s t
    have q2 := ji_lin p (atCol H 0) d d s t
    simp only [ji_white hw,ort,ite_true] at q1
    rw [ji_comm p (atCol H 0) d,ort,ji_self] at q2
    rw [lean_zero,ji_lin,ji_comm p (atCol H 0) r,ji_comm p d r,q1,q2]
    linear_combination u
  have p1 : jointInner p (atCol f 0) (atCol f 1)=0 := by
    dsimp only [f]
    rw [lean_zero,lean_one,ji_lin,ji_white hw,ort]
    norm_num
  have p2 : jointInner p (atCol f 1) (atCol f 1)=1 := by
    dsimp only [f]
    simp [lean_one,ji_white hw]
  have p3 := (ji_comm p (atCol f 1) (atCol f 0)).trans p1
  fin_cases i <;> fin_cases j <;> simp [p0,p1,p2,p3]

end
end Suspension
