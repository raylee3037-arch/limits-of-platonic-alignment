import Coverage
import UnknownMemory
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

open PhysicalID
variable {X Y I : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [Fintype I]

theorem form_energy (g : I → X) (r : ℝ) (w : I → ℝ) :
    form (fun i j => ⟪g i,g j⟫_ℝ-r^2) w =
      ‖∑ i, w i • g i‖^2 - ((∑ i, w i)*r)^2 := by
  have h : ((∑ i, w i)*r)^2 = ∑ i, ∑ j, w i*w j*r^2 := by
    rw [mul_pow,pow_two]
    simp only [← sum_mul,← mul_sum]
  rw [h,← real_inner_self_eq_norm_sq, sum_inner,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left,real_inner_smul_right]
  ring

theorem hull_cone (g : I → X) {r : ℝ} (hr : 0 < r) :
    (∀ u ∈ convexHull ℝ (Set.range g), r ≤ ‖u‖) ↔
      positiveCone (fun i j => ⟪g i,g j⟫_ℝ-r^2) := by
  constructor
  · intro h w hw
    rw [form_energy,sub_nonneg]
    have hn : 0 ≤ ∑ i, w i := sum_nonneg (fun i _ => hw i)
    rcases hn.eq_or_lt with he|he
    · rw [← he,zero_mul];simp
    have m := mem_convexHull_of_exists_fintype (fun i => (∑ i, w i)⁻¹*w i) g
      (fun i => mul_nonneg (inv_nonneg.mpr he.le) (hw i))
      (by rw [← mul_sum,inv_mul_cancel₀ he.ne'])
      (fun i => Set.mem_range_self i)
      (show (∑ i, ((∑ i, w i)⁻¹*w i) • g i) = (∑ i, w i)⁻¹ • (∑ i, w i • g i) by
        rw [Finset.smul_sum];simp only [smul_smul])
    have v := h _ m
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),inv_mul_eq_div,
        le_div_iff₀ he,mul_comm] at v
    exact pow_le_pow_left₀ (mul_nonneg he.le hr.le) v 2
  · intro h u hu
    have l := mixtures_hull (fun i => ({g i} : Set X))
      (fun i => convex_singleton _) (fun i => Set.singleton_nonempty _)
    have e0 : (⋃ i, ({g i} : Set X)) = Set.range g := by
      ext z
      simp [Set.mem_range,eq_comm]
    rw [e0] at l
    rw [← l] at hu
    obtain ⟨w,f,hw,e,hf,rfl⟩ := hu
    have eq : f = g := funext fun i => hf i
    subst f
    have v := h w hw
    rw [form_energy,e,one_mul,sub_nonneg,sq_le_sq₀ hr.le (norm_nonneg _)] at v
    exact v

theorem measured_deployment [CompleteSpace X] [Nonempty I]
    (J : I → X → Y) (b : I → Y) (g : I → X)
    (hj : ∀ i x, ‖J i x‖ = ‖x‖) (hb : ∀ i, ‖b i‖ = 1)
    (proj : ∀ i x, ⟪J i x,b i⟫_ℝ = ⟪x,g i⟫_ℝ) {c : ℝ} (hc : 0 < c)
    (tight : 0 < 2*c^2-1)
    (M : I → I → ℝ) (a : I → ℝ) (ha : ∀ i, 0 < a i)
    (obs : ∀ i j, M i j = a i*a j*(⟪g i,g j⟫_ℝ-(2*c^2-1)^2)) :
    ApparatusFits J b c ↔ positiveCone M := by
  have h := (apparatus_orbit J b g hj hb proj hc tight).trans (hull_cone g tight)
  have e : M = (fun i j => a i*a j*(⟪g i,g j⟫_ℝ-(2*c^2-1)^2)) :=
    funext fun i => funext (obs i)
  rw [e,scale_all _ _ ha]
  exact h

#print axioms form_energy
#print axioms hull_cone
#print axioms measured_deployment

end
end ActiveID
