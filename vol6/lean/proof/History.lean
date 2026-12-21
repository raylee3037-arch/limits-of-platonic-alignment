import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
/-! Two-frame linear heads. Entrywise eight-sign loss decomposition, followed
by the matrix classification after taking a normalized subsequential limit.
A and B are the two limiting means, X and Y their half-sum and half-difference. -/
namespace Stable
open Matrix

theorem history_error (u v w z x y a b : ℝ) :
    ((u+w-x-y-a)^2 + (u+w-x-y+a)^2 + (u-w-x+y-b)^2 + (u-w-x+y+b)^2 +
     (v+z-x-y-a)^2 + (v+z-x-y+a)^2 + (v-z-x+y-b)^2 + (v-z-x+y+b)^2)/8 =
    ((u-x)^2 + (v-x)^2 + (w-y)^2 + (z-y)^2 + a^2+b^2)/2 := by ring

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℝ

theorem history_involution {A B U X : Mat} (a : A ∈ orthogonalGroup I ℝ)
    (b : B ∈ orthogonalGroup I ℝ) (x : X + X = A+B)
    (p : U*A = X) (q : U*B = X) :
    (B*Aᵀ)ᵀ = B*Aᵀ ∧ (B*Aᵀ)*(B*Aᵀ) = 1 := by
  have aa : A*Aᵀ = 1 := (mem_orthogonalGroup_iff I ℝ).mp a
  have bb : B*Bᵀ = 1 := (mem_orthogonalGroup_iff I ℝ).mp b
  have a' : Aᵀ*A = 1 := (mem_orthogonalGroup_iff' I ℝ).mp a
  have p' := congrArg (fun M : Mat => M*Aᵀ) x
  have q' := congrArg (fun M : Mat => M*Bᵀ) x
  rw [add_mul,add_mul,← p,mul_assoc,aa,mul_one] at p'
  rw [add_mul,add_mul,← q,mul_assoc,bb,mul_one] at q'
  have eq : A*Bᵀ = B*Aᵀ := by
    rw [add_comm (A*Bᵀ) 1] at q'
    exact add_left_cancel (q'.symm.trans p')
  refine ⟨by rw [transpose_mul,transpose_transpose,eq],?_⟩
  nth_rw 2 [← eq]
  rw [mul_assoc,← mul_assoc Aᵀ A Bᵀ,a',one_mul,bb]

theorem history_projection {A B U X Y : Mat}
    (a : A ∈ orthogonalGroup I ℝ) (b : B ∈ orthogonalGroup I ℝ)
    (l : X+Y=A) (r : X-Y=B) (p : U*A=X) (q : U*B=X) :
    ∃ P : Mat, Pᵀ = P ∧ P*P = P ∧ P*A = Y ∧ (1-P)*A = X := by
  have x : X+X=A+B := by rw [← l,← r];module
  have hh := history_involution a b x p q
  let T := B*Aᵀ
  have h1 : Tᵀ=T := hh.1
  have h2 : T*T=1 := hh.2
  have h3 : T*A=B := by
    unfold T
    rw [mul_assoc,(mem_orthogonalGroup_iff' I ℝ).mp a,mul_one]
  let P : Mat := (1/2 : ℝ) • (1-T)
  have hy : P*A=Y := by
    unfold P
    rw [smul_mul_assoc,sub_mul,one_mul,h3,← l,← r]
    module
  refine ⟨P,?_,?_,hy,?_⟩
  · unfold P
    rw [transpose_smul,transpose_sub,transpose_one,h1]
  · unfold P
    rw [smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,mul_sub,h2,one_mul,one_mul,mul_one]
    module
  rw [sub_mul,one_mul,hy,← l,add_sub_cancel_right]

theorem history_lift {P : Mat} (pp : P*P=P) (A : Mat) {δ : ℝ} (d : δ ≠ 0) :
    let X := (1-P)*A
    let Y := P*A
    let W := δ⁻¹ • P
    (1-P)*(X+Y)=X ∧ (1-P)*(X-Y)=X ∧ W*(δ • Y)=Y := by
  dsimp only
  have e : (1-P)*P = 0 := by rw [sub_mul,one_mul,pp,sub_self]
  have f : (1-P)*(1-P) = 1-P := by rw [mul_sub,mul_one,e,sub_zero]
  rw [mul_add,mul_sub (1-P) ((1-P)*A),← mul_assoc,← mul_assoc (1-P) P,
      f,e,zero_mul,add_zero,sub_zero,smul_mul_assoc,mul_smul_comm,
      ← mul_assoc P P,pp,inv_smul_smul₀ d]
  exact ⟨rfl,rfl,rfl⟩

theorem history_exact {A B X Y : Mat} (l : X+Y=A) (r : X-Y=B) :
    (∃ U W : Mat, U*A=X ∧ U*B=X ∧ W*0=Y) ↔ A=B := by
  constructor
  · rintro ⟨U,W,_,_,d⟩
    rw [← l,← r,← d,mul_zero,sub_zero,add_zero]
  intro ab
  have e : X+Y=X-Y := l.trans (ab.trans r.symm)
  have y : Y=0 := by
    have ee := congrArg (fun M : Mat => (1/2 : ℝ) • (M - (X-Y))) e
    rw [sub_self,smul_zero] at ee
    calc
      Y = (1/2 : ℝ) • (X+Y-(X-Y)) := by module
      _ = 0 := ee
  refine ⟨1,0,?_,?_,?_⟩ <;> simp [← l,← r,y]

theorem history_iff {A B X Y : Mat} (a : A ∈ orthogonalGroup I ℝ)
    (b : B ∈ orthogonalGroup I ℝ) (l : X+Y=A) (r : X-Y=B) :
    (∃ U : Mat, U*A=X ∧ U*B=X) ↔
    (∃ P : Mat, Pᵀ=P ∧ P*P=P ∧ P*A=Y ∧ (1-P)*A=X) := by
  constructor
  · rintro ⟨U,p,q⟩
    exact history_projection a b l r p q
  rintro ⟨P,_,pp,y,x⟩
  have u := history_lift pp A (show (1 : ℝ) ≠ 0 by exact one_ne_zero)
  dsimp only at u
  rw [x,y,l,r] at u
  exact ⟨1-P,u.1,u.2.1⟩

end Stable
