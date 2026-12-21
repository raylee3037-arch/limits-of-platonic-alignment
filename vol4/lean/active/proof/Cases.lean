import Two
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace ActiveID
noncomputable section
open Finset
open scoped Classical InnerProductSpace

def limit28 : ℝ := (2*(1-(28/100:ℝ)/2)^2-1)^2

def yes28 (a b c : ℝ) : Prop := cone (a-limit28) (b-limit28) (c-limit28)

theorem witness_base : yes28 (11/27) (5/9) 0 := by
  norm_num [yes28,cone_iff,limit28]

theorem witness_drop11 : ¬yes28 (1/3) (5/9) 0 := by
  norm_num [yes28,cone_iff,limit28]

theorem witness_drop22 : ¬yes28 (11/27) (1/2) 0 := by
  norm_num [yes28,cone_iff,limit28]

theorem witness_drop12 : ¬yes28 (11/27) (5/9) (-1/(9*Real.sqrt 3)) := by
  intro h
  have bad := h 1 1 zero_le_one zero_le_one
  have h3 : Real.sqrt 3 ≤ 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have k : -1/(9*Real.sqrt 3) ≤ -1/18 := by
    rw [div_le_iff₀ (by positivity : 0 < 9*Real.sqrt 3)]
    linarith
  unfold limit28 at bad
  linarith

theorem first_knot {q : ℝ} (h0 : 0 ≤ q) (h : q ≤ 1/4) :
    ∃ w : ℝ, w ∈ Set.Icc (0:ℝ) 1 ∧ q/2 = w*(1/8) ∧ q = w*(1/4) := by
  exact ⟨4*q,⟨by linarith,by linarith⟩,by ring,by ring⟩

theorem last_knot {q : ℝ} (h : 1/4 ≤ q) (h1 : q ≤ 1/2) :
    ∃ w : ℝ, w ∈ Set.Icc (0:ℝ) 1 ∧ q/2 = w*(1/8)+(1-w)*(1/4) ∧
       1/4 = w*(1/4)+(1-w)*(1/4) := by
  exact ⟨2-4*q,⟨by linarith,by linarith⟩,by ring,by ring⟩

theorem two_knots {q : ℝ} (h0 : 0 ≤ q) (h : q ≤ 3/4) :
    ∃ w z : ℝ, w ∈ Set.Icc (0:ℝ) 1 ∧ z ∈ Set.Icc (0:ℝ) 1 ∧
     min q (1/2)/2 + max 0 (q-1/2) = w*(1/4)+(1-w)*z ∧
     2*q/3 = w*(1/3)+(1-w)*z := by
  rcases le_total q (1/2) with e|e
  · rw [min_eq_left e,max_eq_left (by linarith : q-1/2 ≤ 0)]
    exact ⟨2*q,0,⟨by linarith,by linarith⟩,⟨le_rfl,zero_le_one⟩,by ring,by ring⟩
  · rw [min_eq_right e,max_eq_right (by linarith : 0 ≤ q-1/2)]
    exact ⟨3-4*q,1/2,⟨by linarith,by linarith⟩,⟨by norm_num,by norm_num⟩,by ring,by ring⟩

/-- A hidden two-by-two switch is invisible at a merged sender symbol
and changes the uncentered cross total by precisely this positive gap. -/
theorem swap_gap {a b x y : ℝ} (h : a < b) (k : x < y) :
    a*x+b*y-(a*y+b*x) = (b-a)*(y-x) ∧ a*y+b*x < a*x+b*y := by
  constructor
  · ring
  · nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr k)]

#print axioms witness_base
#print axioms witness_drop11
#print axioms witness_drop22
#print axioms witness_drop12
#print axioms first_knot
#print axioms last_knot
#print axioms two_knots
#print axioms swap_gap

end
end ActiveID
