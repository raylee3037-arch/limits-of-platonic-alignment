import Triangle
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The quarter ceiling and its rigidity for a rectangular system of
admissible sources. A family of probability rows reaches the ceiling
only when a triangle is present in their supports. -/
namespace Suspension
noncomputable section
open Finset
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

structure Rows (a : I → J → ℝ) : Prop where
  nn : ∀ i j, 0≤a i j
  total : ∀ i, ∑ j, a i j=1
  missing : ∀ j, ∃ i, a i j=0

def Quarter (a : I → J → ℝ) := ∀ i k, i≠k → 1/4 ≤ ∑ j, a i j*a k j

variable {a : I → J → ℝ}

theorem peak_pair [Nonempty I] [Nonempty J] (h : Rows a) :
    ∃ i k j, i≠k ∧ a k j=0 ∧ (∀ r t, a r t≤a i j) ∧
        (∑ t, a i t*a k t)≤a i j*(1-a i j) := by
  obtain ⟨⟨i,j⟩,_,m⟩ := exists_max_image (univ : Finset (I × J)) (fun v => a v.1 v.2) univ_nonempty
  have top (r t) : a r t≤a i j := m (r,t) (mem_univ _)
  obtain ⟨k,g⟩ := h.missing j
  have p : 0<a i j := by
    by_contra! e
    have u := sum_le_sum (s:=univ) fun t _ => (top i t).trans e
    rw [h.total,sum_const_zero] at u
    linarith
  have ne : i≠k := fun e => p.ne' ((congrArg (fun r => a r j) e).trans g)
  refine ⟨i,k,j,ne,g,top,?_⟩
  have cell (t) : a i t*a k t ≤ a i t*a i j - (if t=j then a i j*a i j else 0) := by
    by_cases u : t=j
    · simp [u,g]
    rw [ite_eq_right u,sub_zero]
    exact mul_le_mul_of_nonneg_left (top k t) (h.nn _ _)
  have e := sum_le_sum (s:=univ) fun t _ => cell t
  rw [sum_sub_distrib,← sum_mul,h.total] at e
  simp only [sum_ite_eq',mem_univ,↓reduceIte] at e
  linarith

theorem quarter_peak [Nonempty I] [Nonempty J] (h : Rows a) (q : Quarter a) :
    (∀ r t, a r t≤1/2) ∧ ∃ i j, a i j=1/2 := by
  obtain ⟨i,k,j,n,_,top,e⟩ := peak_pair h
  have g : a i j=1/2 := by
    by_contra d
    nlinarith [q i k n,sq_pos_of_ne_zero (sub_ne_zero.mpr d)]
  exact ⟨fun r t => (top r t).trans g.le,i,j,g⟩

omit [Fintype I] in
theorem other_half (h : Rows a) (q : Quarter a) (cap : ∀ r t, a r t≤1/2)
    {i k : I} {x y : J} (p : a i x=1/2) (z : a k x=0)
    (ne : y≠x) (pos : 0<a i y) : a k y=1/2 := by
  have diff : i≠k := by
    intro e
    subst i
    linarith
  let f := fun j => a i j*(1/2-a k j)
  have nn (j) : 0≤f j := mul_nonneg (h.nn _ _) (sub_nonneg.mpr (cap k j))
  have all : ∑ j, f j ≤ 1/4 := by
    unfold f
    simp only [mul_sub,sum_sub_distrib,← sum_mul,h.total]
    linarith [q i k diff]
  have xx : f x=1/4 := by unfold f;rw [p,z];norm_num
  have atMost := single_le_sum (s:=univ.erase x) (f:=f) (fun j _ => nn j)
    (mem_erase.mpr ⟨ne,mem_univ y⟩)
  have e := add_sum_erase univ f (mem_univ x)
  have yy : f y=0 := by linarith [nn y]
  have t := (mul_eq_zero.mp yy).resolve_left pos.ne'
  linarith

omit [Fintype I] in
theorem second_site (h : Rows a) {i : I} {x : J} (p : a i x=1/2) :
    ∃ y, y≠x ∧ 0<a i y := by
  by_contra! u
  have t := sum_le_sum (s:=univ.erase x) fun y hy => u y (mem_erase.mp hy).1
  rw [sum_const_zero] at t
  linarith [add_sum_erase univ (a i) (mem_univ x),h.total i]

theorem saturated_pair [Nonempty I] [Nonempty J] (h : Rows a) (q : Quarter a) :
    ∃ i x y, y≠x ∧ a i x=1/2 ∧ a i y=1/2 := by
  obtain ⟨cap,i,x,m⟩ := quarter_peak h q
  obtain ⟨k,t⟩ := h.missing x
  obtain ⟨y,ny,u⟩ := second_site h m
  have v := other_half h q cap m t ny u
  by_cases w : a i y=1/2
  · exact ⟨i,x,y,ny,m,w⟩
  have f : ∃ z, z≠x ∧ z≠y ∧ 0<a i z := by
    by_contra! n
    have r := sum_le_sum (s:=(univ.erase x).erase y)
      fun l hl => n l (mem_erase.mp (mem_erase.mp hl).2).1 (mem_erase.mp hl).1
    rw [sum_const_zero] at r
    have e := add_sum_erase (univ.erase x) (a i) (mem_erase.mpr ⟨ny,mem_univ y⟩)
    exact w (by linarith [h.total i,add_sum_erase univ (a i) (mem_univ x),cap i y])
  obtain ⟨z,nx,nz,p⟩ := f
  exact ⟨k,y,z,nz,v,other_half h q cap m t nx p⟩

theorem triangle_necessary [Nonempty I] [Nonempty J] (h : Rows a) (q : Quarter a) :
    ∃ x y z, y≠x ∧ z≠x ∧ z≠y ∧ ∀ r,
      (0<a r x ∧ 0<a r y) ∨ (0<a r x ∧ 0<a r z) ∨ (0<a r y ∧ 0<a r z) := by
  have cap := (quarter_peak h q).1
  obtain ⟨i,x,y,n,px,py⟩ := saturated_pair h q
  obtain ⟨t,tx⟩ := h.missing x
  obtain ⟨u,uy⟩ := h.missing y
  have ty := other_half h q cap px tx n (by linarith : 0<a i y)
  have ux := other_half h q cap py uy n.symm (by linarith : 0<a i x)
  obtain ⟨z,nz,g⟩ := second_site h ty
  have nx : z≠x := by intro e;rw [e,tx] at g;linarith
  have uz := other_half h q cap ty uy nz g
  refine ⟨x,y,z,n,nx,nz,fun r => ?_⟩
  by_cases rx : a r x=0
  · have ry := other_half h q cap px rx n (by linarith : 0<a i y)
    have rz := other_half h q cap ux rx nx (by linarith : 0<a u z)
    exact Or.inr (Or.inr ⟨by linarith,by linarith⟩)
  have x0 : 0<a r x := lt_of_le_of_ne (h.nn _ _) (Ne.symm rx)
  by_cases ry : a r y=0
  · have rz := other_half h q cap ty ry nz g
    exact Or.inr (Or.inl ⟨x0,by linarith⟩)
  exact Or.inl ⟨x0,lt_of_le_of_ne (h.nn _ _) (Ne.symm ry)⟩

end
end Suspension
