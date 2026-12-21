import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The first-order closure test on four sites in dimension four.
p, q are the two skew planar coefficients, the other four entries
form the off-diagonal block. Edge directions may be unnormalized. -/
namespace Relations
noncomputable section

structure SkewStep where
  p : ℝ
  q : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def fixesTwo (D : SkewStep) (x y u v : ℝ) :=
  D.p*x=0 ∧ D.p*y=0 ∧ D.q*u=0 ∧ D.q*v=0 ∧
  D.a*x+D.b*y=0 ∧ D.c*x+D.d*y=0 ∧ D.a*u+D.c*v=0 ∧ D.b*u+D.d*v=0

def edgeMode (A B C D : SkewStep) (s : ℝ) :=
  fixesTwo A 1 0 1 0 ∧ fixesTwo B 1 1 s 1 ∧
  fixesTwo C 0 1 0 1 ∧ fixesTwo D (-1) 1 (-1) 1 ∧
  A.a+B.a+C.a+D.a=0 ∧ A.b+B.b+C.b+D.b=0 ∧
  A.c+B.c+C.c+D.c=0 ∧ A.d+B.d+C.d+D.d=0

def emptyStep : SkewStep := ⟨0,0,0,0,0,0⟩

theorem close_four {A B C D : SkewStep} {s : ℝ} (h : edgeMode A B C D s) :
    ∃ t : ℝ, (s-1)*t=0 ∧
      A=⟨0,0,0,0,0,-2*t⟩ ∧ B=⟨0,0,t,-t,-t,t⟩ ∧
      C=⟨0,0,-2*t,0,0,0⟩ ∧ D=⟨0,0,0+t,t,t,t⟩ := by
  obtain ⟨p,q,a,b,c,d⟩ := A
  obtain ⟨p',q',a',b',c',d'⟩ := B
  obtain ⟨p'',q'',a'',b'',c'',d''⟩ := C
  obtain ⟨p₃,q₃,a₃,b₃,c₃,d₃⟩ := D
  simp only [edgeMode,fixesTwo,mul_one,mul_zero,mul_neg,zero_add,add_zero,
    SkewStep.mk.injEq] at *
  obtain ⟨⟨rfl,_,rfl,_,rfl,rfl,_,rfl⟩,⟨_,rfl,_,rfl,e,f,g,_⟩,
    ⟨_,rfl,_,rfl,rfl,rfl,rfl,_⟩,⟨_,rfl,_,rfl,i,j,k,_⟩,a0,b0,c0,d0⟩ := h
  refine ⟨a',?_⟩
  repeat' apply And.intro
  all_goals first | rfl | linarith

theorem four_stable_iff (s : ℝ) :
    (∀ A B C D, edgeMode A B C D s →
      A=emptyStep ∧ B=emptyStep ∧ C=emptyStep ∧ D=emptyStep) ↔ s≠1 := by
  constructor
  · intro h e
    subst s
    have y := h ⟨0,0,0,0,0,-2⟩ ⟨0,0,1,-1,-1,1⟩ ⟨0,0,-2,0,0,0⟩ ⟨0,0,1,1,1,1⟩
      (by norm_num [edgeMode,fixesTwo])
    norm_num [emptyStep] at y
  · intro e A B C D h
    obtain ⟨t,w,rfl,rfl,rfl,rfl⟩ := close_four h
    have v := (mul_eq_zero.mp w).resolve_left (sub_ne_zero.mpr e)
    simp [v,emptyStep]

end
end Relations
