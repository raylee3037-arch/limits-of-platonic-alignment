import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! A simultaneous obstruction on a triangle. Each edge cross-moment
is an orthogonal matrix divided by four. We check the determinants,
the traces, the attainment separately, and the joint loss. -/
namespace Suspension
noncomputable section

structure Square2 where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def det2 (A : Square2) := A.a*A.d-A.b*A.c
def tr2 (A : Square2) := A.a+A.d
def turn (A : Square2) : Square2 := ⟨A.a,A.c,A.b,A.d⟩
def after (A B : Square2) : Square2 :=
  ⟨A.a*B.a+A.b*B.c,A.a*B.b+A.b*B.d,A.c*B.a+A.d*B.c,A.c*B.b+A.d*B.d⟩
def unit2 : Square2 := ⟨1,0,0,1⟩
def flip2 : Square2 := ⟨1,0,0,-1⟩
def Ortho2 (A : Square2) :=
  A.a^2+A.c^2=1 ∧ A.b^2+A.d^2=1 ∧ A.a*A.b+A.c*A.d=0

theorem det_after (A B : Square2) : det2 (after A B) = det2 A * det2 B := by
  unfold det2 after
  ring

theorem squared_det {A : Square2} (h : Ortho2 A) : det2 A^2=1 := by
  obtain ⟨x,y,z⟩ := h
  unfold det2
  linear_combination (A.b^2+A.d^2)*x + y - (A.a*A.b+A.c*A.d)*z

theorem ortho_turn {A : Square2} (h : Ortho2 A) : Ortho2 (turn A) := by
  obtain ⟨x,y,z⟩ := h
  simp only [Ortho2,turn]
  have b : A.b^2 = A.c^2 := by
    linear_combination -(A.b^2)*x + (A.c^2)*y + (A.a*A.b-A.c*A.d)*z
  have u : A.a^2+A.b^2=1 := by linarith
  have v : A.c^2+A.d^2=1 := by linarith
  refine ⟨u,v,?_⟩
  have q := squared_det (A:=A) ⟨x,y,z⟩
  unfold det2 at q
  have e : (A.a*A.c+A.b*A.d)^2=0 := by
    linear_combination (A.c^2+A.d^2)*u + v - q
  exact sq_eq_zero_iff.mp e

theorem ortho_product {A B : Square2} (h : Ortho2 A) (k : Ortho2 B) :
    Ortho2 (after A B) := by
  obtain ⟨x,y,z⟩ := h
  obtain ⟨u,v,w⟩ := k
  simp only [Ortho2,after]
  refine ⟨?_,?_,?_⟩
  · linear_combination B.a^2*x + B.c^2*y + 2*B.a*B.c*z + u
  · linear_combination B.b^2*x + B.d^2*y + 2*B.b*B.d*z + v
  · linear_combination B.a*B.b*x + B.c*B.d*y + (B.a*B.d+B.b*B.c)*z + w

theorem reflected_trace {A : Square2} (h : Ortho2 A) (r : det2 A= -1) :
    tr2 A = 0 := by
  unfold det2 at r
  unfold tr2
  nlinarith [h.1,h.2.1,sq_nonneg (A.b-A.c)]

def normalized (A X Y : Square2) := after (turn X) (after A Y)
def edgeError (A X Y : Square2) := 2-tr2 (normalized A X Y)/4

theorem orthogonal_edge {A X Y : Square2} (u : Ortho2 A) (v : Ortho2 X) (w : Ortho2 Y) :
    3/2 ≤ edgeError A X Y := by
  have h := ortho_product (ortho_turn v) (ortho_product u w)
  let T := normalized A X Y
  have h' : Ortho2 T := h
  change 3/2 ≤ 2-(T.a+T.d)/4
  nlinarith [h'.1,h'.2.1,sq_nonneg T.b,sq_nonneg T.c,sq_nonneg (T.a-1),sq_nonneg (T.d-1)]

theorem sign_loop {a b c : ℝ} (ha : a^2=1) (hb : b^2=1) (hc : c^2=1)
    (p : a*b*c= -1) : a= -1 ∨ b= -1 ∨ c= -1 := by
  by_contra! k
  have one (x : ℝ) (e : x^2=1) (ne : x≠ -1) : x=1 := by
    have t : (x-1)*(x+1)=0 := by nlinarith
    rcases mul_eq_zero.mp t with h|h
    · linarith
    · exact False.elim (ne (by linarith))
  rw [one _ ha k.1,one _ hb k.2.1,one _ hc k.2.2] at p
  norm_num at p

theorem negative_loop {A B C X Y Z : Square2}
    (a : Ortho2 A) (b : Ortho2 B) (c : Ortho2 C) (loop : det2 A*det2 B*det2 C= -1)
    (x : Ortho2 X) (y : Ortho2 Y) (z : Ortho2 Z) :
    edgeError A X Y=2 ∨ edgeError B Y Z=2 ∨ edgeError C Z X=2 := by
  have e : det2 (normalized A X Y)*det2 (normalized B Y Z)*det2 (normalized C Z X)= -1 := by
    have s (T) : det2 (turn T) = det2 T := by unfold det2 turn;ring
    simp only [normalized,det_after,s]
    calc
      _ = (det2 A*det2 B*det2 C)*(det2 X)^2*(det2 Y)^2*(det2 Z)^2 := by ring
      _ = -1 := by rw [loop,squared_det x,squared_det y,squared_det z];norm_num
  have h : Ortho2 (normalized A X Y) := ortho_product (ortho_turn x) (ortho_product a y)
  have i : Ortho2 (normalized B Y Z) := ortho_product (ortho_turn y) (ortho_product b z)
  have j : Ortho2 (normalized C Z X) := ortho_product (ortho_turn z) (ortho_product c x)
  rcases sign_loop (squared_det h) (squared_det i) (squared_det j) e with f|f|f
  · exact Or.inl (by simp [edgeError,reflected_trace h f])
  · exact Or.inr (Or.inl (by simp [edgeError,reflected_trace i f]))
  · exact Or.inr (Or.inr (by simp [edgeError,reflected_trace j f]))

theorem explicit_loop :
    Ortho2 unit2 ∧ Ortho2 flip2 ∧ det2 unit2*det2 unit2*det2 flip2= -1 ∧
    edgeError unit2 unit2 unit2=3/2 ∧ edgeError flip2 unit2 flip2=3/2 ∧
    edgeError flip2 unit2 unit2=2 := by
  norm_num [Ortho2,edgeError,det2,tr2,normalized,turn,after,unit2,flip2]

end
end Suspension
