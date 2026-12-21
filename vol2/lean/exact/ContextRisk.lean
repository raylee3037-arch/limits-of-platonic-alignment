import Original
import Bottleneck

/-! The approximate obstruction for the actual squared law of the project 002
tensor. All expectations here are on Event T, with its verified normalization. -/
namespace Align
noncomputable section
open Finset Blind
variable {I : Type} [Fintype I] {m : ℕ}

def contextRisk (T : Tri I) (f g : I × I → Vec m) (Q : Rotation m) :=
   ∑ s : Event T, law T s * ‖f (leftView T s) - Q (g (rightView T s))‖^2

def attainable (T : Tri I) (m : ℕ) : Set ℝ :=
  {x | ∃ (f g : I × I → Vec m) (Q : Rotation m),
    White (law T) (f ∘ leftView T) ∧ White (law T) (g ∘ rightView T) ∧
    contextRisk T f g Q = x}

theorem zero_attained (T : Tri I) (h : Context T m) : IsLeast (attainable T m) 0 := by
  obtain ⟨f,g,Q,hf,hg,e⟩ := h
  refine ⟨⟨f,g,Q,hf,hg,?_⟩,?_⟩
  · simp [contextRisk,e]
  · rintro _ ⟨f',g',Q',_,_,rfl⟩
    exact sum_nonneg (fun s _ => mul_nonneg (law_pos T s).le (sq_nonneg _))

variable [DecidableEq I] {z : I} {B C : Sq I}

def contextWeight (z : I) (B C : Sq I) (a : I) :=
  (wt z a)^2 * (Fintype.card I : ℝ)^2 / ∑ t, sqMass (both B C (heavy z)) t

theorem heavy_law (p : Pair z B C) (s : Event (both B C (heavy z))) :
    law (both B C (heavy z)) s =
      contextWeight z B C s.val.1 * unif I s.val.2.1 * unif I s.val.2.2 := by
  have : Nonempty I := ⟨z⟩
  have hd : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have : Nonempty (Event (both B C (heavy z))) := ⟨s⟩
  have hp := (total_pos (both B C (heavy z))).ne'
  simp only [law,sqMass,heavy_entry,mul_pow,p.left.sign,p.right.sign,mul_one,
    contextWeight,unif] at hp ⊢
  field_simp

theorem heavy_average (p : Pair z B C) (hd : 4 ≤ Fintype.card I) (u : I → I → I → ℝ) :
    (∑ s : Event (both B C (heavy z)), law (both B C (heavy z)) s *
      u s.val.1 s.val.2.1 s.val.2.2) =
    ∑ a, contextWeight z B C a * ∑ j, unif I j * ∑ k, unif I k * u a j k := by
  let e : (I × I × I) ≃ Event (both B C (heavy z)) :=
    ⟨fun s => ⟨s,heavy_support p hd _ _ _⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  rw [← e.sum_comp,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,heavy_law p,mul_sum,mul_assoc]
  rfl

theorem heavy_weights (p : Pair z B C) (hd : 4 ≤ Fintype.card I) :
    Weights (contextWeight z B C) := by
  have : Nonempty I := ⟨z⟩
  have : Nonempty (Event (both B C (heavy z))) :=
    ⟨⟨(z,z,z),heavy_support p hd z z z⟩⟩
  constructor
  · exact fun _ => div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (total_pos _).le
  · have e := heavy_average p hd (fun _ _ _ => 1)
    simp only [mul_one,unif_one,law_one] at e
    exact e.symm

theorem heavy_marginals (p : Pair z B C) (hd : 4 ≤ Fintype.card I) (u : I × I → ℝ) :
    let T := both B C (heavy z)
    let W := marginal (contextWeight z B C) (fun _ => unif I)
    (∑ s, law T s * u (leftView T s)) = (∑ a, W a * u a) ∧
    (∑ s, law T s * u (rightView T s)) = (∑ a, W a * u a) := by
  have : Nonempty I := ⟨z⟩
  constructor
  · unfold leftView
    rw [heavy_average p hd (fun a j _ => u (a,j)),Fintype.sum_prod_type]
    simp only [marginal,← sum_mul,unif_one,one_mul,mul_assoc,← mul_sum]
  · unfold rightView
    rw [heavy_average p hd (fun a _ k => u (a,k)),Fintype.sum_prod_type]
    simp only [marginal,← sum_mul,unif_one,one_mul,mul_assoc,← mul_sum]

end
end Align
