import Fitted
/-! Direct phase model of arbitrary width. The phase law has only its
constant, the specified feature columns, and a null complement. -/
namespace Suspension
noncomputable section
open Finset Align Approx
open scoped InnerProductSpace
variable {X : Type} [Fintype X] {m : ℕ}

def phasePairs (p : X → ℝ) (H : X → Vec m) (ρ : ℝ) :=
  fun x y => p x*p y*(1+ρ*⟪H x,H y⟫_ℝ)

def corrVec (p : X → ℝ) (H : X → Vec m) (f : X → ℝ) :=
  ∑ x, (p x*f x) • H x

theorem corr_proj (p : X → ℝ) (H : X → Vec m) (f : X → ℝ) (v : Vec m) :
    ⟪corrVec p H f,v⟫_ℝ=∑ x, p x*f x*⟪H x,v⟫_ℝ := by
  simp only [corrVec,sum_inner,real_inner_smul_left]

theorem phase_valid {p : X → ℝ} {H : X → Vec m} (μ : ∀ x, 0<p x)
    (mass : ∑ x, p x=1) (hw : White p H) {ρ : ℝ}
    (ok : ∀ x y, 0≤1+ρ*⟪H x,H y⟫_ℝ) :
    PositivePairs p (phasePairs p H ρ) := by
  refine ⟨fun x y => mul_nonneg (mul_pos (μ _) (μ _)).le (ok x y),?_,?_⟩
  · intro x y
    simp only [phasePairs,mul_comm (p x) (p y),real_inner_comm (H x)]
  · intro x
    have l (y) : phasePairs p H ρ x y=p x*p y+p x*ρ*(p y*⟪H y,H x⟫_ℝ) := by
      rw [phasePairs,real_inner_comm]
      ring
    simp only [l,sum_add_distrib,← mul_sum,mass,project_mean hw,mul_zero,mul_one,add_zero]

theorem centered_score (p : X → ℝ) (H : X → Vec m) (ρ : ℝ) (f : X → ℝ)
    (cen : wt p f=0) :
    tableScore (phasePairs p H ρ) f = ρ*⟪corrVec p H f,corrVec p H f⟫_ℝ := by
  have k (x y) : phasePairs p H ρ x y*f x*f y=
      (p x*f x)*(p y*f y)+ρ*(p x*f x*⟪H x,(p y*f y) • H y⟫_ℝ) := by
    rw [phasePairs,real_inner_smul_right]
    ring
  unfold wt at cen
  rw [corr_proj]
  simp only [tableScore,k,sum_add_distrib,← mul_sum,cen,mul_zero,zero_add,
    corrVec,inner_sum]

theorem corr_loss {p : X → ℝ} {H : X → Vec m} (hw : White p H) (f : X → ℝ) :
    let v := corrVec p H f
    quad p (fun x => f x-⟪H x,v⟫_ℝ)=quad p f-⟪v,v⟫_ℝ := by
  let v := corrVec p H f
  have e (x) : p x*(f x-⟪H x,v⟫_ℝ)^2=p x*(f x)^2-2*(p x*f x*⟪H x,v⟫_ℝ)
        +p x*(⟪H x,v⟫_ℝ*⟪H x,v⟫_ℝ) := by ring
  change quad p (fun x => f x-⟪H x,v⟫_ℝ)=quad p f-⟪v,v⟫_ℝ
  simp only [quad,e,sum_add_distrib,sum_sub_distrib,← mul_sum,project_cov hw,← corr_proj]
  change _-2*⟪v,v⟫_ℝ+_=_-⟪v,v⟫_ℝ
  ring

theorem quad_zero {p : X → ℝ} (μ : ∀ x, 0<p x) (f : X → ℝ) (h : quad p f=0) :
    ∀ x, f x=0 := by
  intro x
  have t := (sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (μ i).le (sq_nonneg (f i)))).mp h x (mem_univ _)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp t).resolve_left (μ x).ne')

theorem phase_cap {p : X → ℝ} {H : X → Vec m} (μ : ∀ x, 0<p x)
    (hw : White p H) {ρ : ℝ} (pos : 0<ρ) :
    UpperAt p (phasePairs p H ρ) ρ ∧
    ∀ f, wt p f=0 → tableScore (phasePairs p H ρ) f = ρ*quad p f →
      ∃ v, ∀ x, f x = ⟪H x,v⟫_ℝ := by
  constructor
  · intro f cen
    rw [centered_score _ _ _ _ cen]
    apply mul_le_mul_of_nonneg_left _ pos.le
    rw [← sub_nonneg,← corr_loss hw f]
    exact sum_nonneg fun i _ => mul_nonneg (μ i).le (sq_nonneg _)
  · intro f cen eq
    rw [centered_score _ _ _ _ cen] at eq
    refine ⟨corrVec p H f,fun x => sub_eq_zero.mp (quad_zero μ
      (fun y => f y-⟪H y,corrVec p H f⟫_ℝ) ?_ x)⟩
    rw [corr_loss hw f,mul_left_cancel₀ pos.ne' eq,sub_self]

theorem phase_attains {p : X → ℝ} {H : X → Vec m} (hw : White p H) (ρ : ℝ) :
    Reaches p (phasePairs p H ρ) ρ H := by
  refine ⟨hw,fun j => ?_⟩
  rw [centered_score _ _ _ _ (white_scalar hw j).1]
  have e : corrVec p H (atCol H j) = EuclideanSpace.basisFun (Fin m) ℝ j := by
    ext k
    rw [← EuclideanSpace.inner_basisFun_real, corr_proj,
      ← EuclideanSpace.inner_basisFun_real (Fin m) (EuclideanSpace.basisFun (Fin m) ℝ j) k,
      orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal]
    simp only [EuclideanSpace.inner_basisFun_real,atCol,mul_assoc]
    exact hw.2 j k
  rw [e,orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal]
  simp

end
end Suspension
