import CyclicBank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-! A joint compressor is free to correlate its posterior across groups.
We use only tests that can be performed in the same future. The terms
of each local certificate may have either sign. -/
namespace Relations
open Finset
noncomputable section
open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X]

theorem joint_certificate {J : I → Type} [∀ i, Fintype (J i)]
    (p : X → ℝ) (nn : ∀ x,0 ≤ p x) (x : X)
    (V : ∀ i, J i → X → ℝ) (b : ∀ i, J i → ℝ)
    (nonneg : ∀ i t, 0 ≤ ∑ j, V i j t) (covers : ∀ i, ∑ j, V i j x=1)
    (mixed : ∀ h : ∀ i, J i, ∑ t,p t*∏ i,V i (h i) t=∏ i,b i (h i)) :
    p x ≤ ∏ i, ∑ j, b i j := by
  classical
  have upper : ∑ t,p t*(∏ i, ∑ j, V i j t)=∏ i, ∑ j, b i j := by
    simp only [Fintype.prod_sum (κ:=J), mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun h _ => mixed h
  have lb := single_le_sum (f:=fun t => p t*(∏ i, ∑ j, V i j t))
    (fun t _ => mul_nonneg (nn t) (prod_nonneg fun i _ => nonneg i t)) (mem_univ x)
  rw [upper] at lb
  simpa only [covers,prod_const_one,mul_one] using lb

def choiceEdge : Fin 6 → Fin 4 × Fin 4
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (0,3)
  | 3 => (1,2)
  | 4 => (1,3)
  | _ => (2,3)

def edgeTerm (w : Fin 4 → X → Fin 4) (x t : X) (j : Fin 6) : ℝ :=
  (price2 (w (choiceEdge j).1 t-w (choiceEdge j).1 x)
    (w (choiceEdge j).2 t-w (choiceEdge j).2 x):ℝ)/48

omit [Fintype X] in
theorem edge_cover (w : Fin 4 → X → Fin 4) (x t : X)
    (ok : ∀ y, w 0 y+w 1 y+w 2 y+w 3 y=0) :
    0 ≤ ∑ j,edgeTerm w x t j ∧ ∑ j,edgeTerm w x x j=1 := by
  let z (i : Fin 4) := w i t-w i x
  have live : z 0+z 1+z 2+z 3=0 := by
    unfold z
    rw [sub_add_sub_comm,sub_add_sub_comm,sub_add_sub_comm,ok,ok,sub_self]
  have iden : ∑ j,edgeTerm w x t j =
      (price6 (z 0) (z 1) (z 2) (z 3):ℝ)/48 := by
    simp [Fin.sum_univ_succ,edgeTerm,price6,z,choiceEdge]
    ring
  rw [iden,two_special _ _ _ _ live]
  constructor
  · split <;> norm_num
  · norm_num [Fin.sum_univ_succ,edgeTerm,choiceEdge,price2]

def JointPairs (p : X → ℝ) (w : I → Fin 4 → X → Fin 4) :=
  ∀ (h : I → Fin 6) (f : I → Fin 4 → Fin 4 → ℝ),
    ∑ t,p t*∏ i,f i (w i (choiceEdge (h i)).1 t) (w i (choiceEdge (h i)).2 t) =
    ∏ i, (∑ a,∑ b,f i a b)/16

theorem shifted_price (u v : Fin 4) :
    (∑ a, ∑ b, (price2 (a-u) (b-v):ℝ)/48)/16 = 1/192 := by
  let k (a b : Fin 4) := (price2 a b:ℝ)
  have row (a : Fin 4) : ∑ b, k (a-u) (b-v)=∑ b, k (a-u) b :=
    Equiv.sum_comp (Equiv.subRight v) (k (a-u))
  have col : ∑ a, ∑ b, k (a-u) b=∑ a, ∑ b, k a b :=
    Equiv.sum_comp (Equiv.subRight u) (fun a => ∑ b, k a b)
  change (∑ a, ∑ b, k (a-u) (b-v)/48)/16 = _
  simp only [← sum_div,row,col]
  simp only [k,← Int.cast_sum,total_price2]
  norm_num

theorem cyclic_separate_requests (p : X → ℝ) (w : I → Fin 4 → X → Fin 4)
    (nn : ∀ t, 0≤p t) (cap : JointPairs p w)
    (ok : ∀ i y, w i 0 y+w i 1 y+w i 2 y+w i 3 y=0)
    (x : X) : p x ≤ (1/32:ℝ)^Fintype.card I := by
  have t := joint_certificate (J:=fun _ : I => Fin 6) p nn x
    (fun i j y => edgeTerm (w i) x y j) (fun _ _ => 1/192)
    (fun i y => (edge_cover (w i) x y (ok i)).1)
    (fun i => (edge_cover (w i) x x (ok i)).2)
  have e (h : I → Fin 6) := cap h (fun i a b =>
    (price2 (a-w i (choiceEdge (h i)).1 x) (b-w i (choiceEdge (h i)).2 x):ℝ)/48)
  simp only [shifted_price] at e
  have hi := t e
  norm_num at hi
  rw [one_div,inv_pow]
  exact hi

end
end Relations
