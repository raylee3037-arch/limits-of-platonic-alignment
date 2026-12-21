import OriginalBound
import Doubled

/-! For output dimension 2(d-1), the actual two tensors in the companion
paper have minima 2(d-1) and 0. The two feasibility problems are nonempty. -/
namespace Align
noncomputable section
open Blind
variable {I : Type} [Fintype I] [DecidableEq I] {z : I} {B C : Sq I}

theorem sharp_old (p : Pair z B C) (hd : 4 ≤ Fintype.card I) {b : ℕ}
    (hb : Fintype.card I = b+1) :
    IsLeast (attainable (both B C (heavy z)) (b+b)) (2*b) ∧
    IsLeast (attainable (both B C (cw z)) (b+b)) 0 := by
  have : Nonempty I := ⟨z⟩
  have hr : Weights (unif I) := ⟨fun i => (unif_pos i).le,unif_one I⟩
  obtain ⟨h,hh⟩ := (white_iff (context_weight_pos p hd) b).mpr hb.ge
  obtain ⟨t,ht⟩ := (white_iff (unif_pos (I := I)) 1).mpr (by omega)
  obtain ⟨_,_,_,_,_,sat⟩ := original p hd
  refine ⟨⟨?_,?_⟩,zero_attained _ ((sat _).mpr (by omega))⟩
  · have hw := doubled_white hr hh ht
    have hv := heavy_white p hd (doubled h t)
    refine ⟨doubled h t,doubled h t,LinearIsometryEquiv.refl ℝ _,hv.1.mpr hw,hv.2.mpr hw,?_⟩
    unfold contextRisk leftView rightView
    simp only [LinearIsometryEquiv.coe_refl, id]
    rw [heavy_average p hd (fun a j k => ‖doubled h t (a,j) - doubled h t (a,k)‖^2)]
    exact doubled_error hr hh ht
  · intro x hx
    have hlow := context_floor p hd hx
    rw [hb,Nat.cast_add,Nat.cast_add,Nat.cast_one] at hlow
    linarith

/-- Quantitative separation for the very same two tensors, not just equal-sized examples. -/
theorem context64 :
    ∃ (I : Type) (_ : Fintype I) (T V : Tri I), Fintype.card I = 64 ∧
      grams T = grams V ∧ observations T = observations V ∧
      Exact T 64 ∧ Exact V 3 ∧
      (∀ m, Context T m ↔ m ≤ 63) ∧ (∀ m, Context V m ↔ m ≤ 126) ∧
      IsLeast (attainable T 126) 126 ∧ IsLeast (attainable V 126) 0 := by
  obtain ⟨I,f,d,z,B,C,h,p⟩ := frames 2
  have hd : Fintype.card I = 64 := h
  obtain ⟨hg,ho,ht,hv,a,b⟩ := original p (by omega)
  obtain ⟨u,v⟩ := sharp_old p (by omega) (b := 63) hd
  rw [hd] at ht a b
  have u' : IsLeast (attainable (both B C (heavy z)) 126) 126 := by
    norm_num at u
    exact u
  exact ⟨I,f,_,_,hd,hg,ho,ht,hv,fun m => (a m).trans (by omega),
    fun m => (b m).trans (by omega),u',v⟩

end
end Align
