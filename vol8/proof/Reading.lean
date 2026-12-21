import Scores

/-! Finite records. Vectors in a view are centered functions multiplied
pointwise by the square root of the actual event probability. -/
namespace Relations
noncomputable section
open Finset Align Approx Module Function
open scoped InnerProductSpace

variable {Ω X Y A : Type} [Fintype Ω] {p : Ω → ℝ} {x : Ω → X} {m : ℕ}

def atEvent (z : view p x) (i : Ω) : ℝ := z.val i / √(p i)
def signal (f : Frame (view p x) m) (i : Ω) (j : Fin m) := atEvent (f j) i

theorem lifts (hp : ∀ i, 0 < p i) (z : view p x) :
    liftCol p (atEvent z)=z.val := by
  ext i
  exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hp i)).ne'

omit [Fintype Ω] in
theorem at_lift (hp : ∀ i, 0 < p i) (q : Ω → ℝ) (i : Ω) :
    liftCol p q i/√(p i)=q i :=
  mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hp i)).ne'

theorem at_inner (hp : ∀ i, 0 < p i) (z w : view p x) :
    ⟪z,w⟫_ℝ = ∑ i, p i*(atEvent z i*atEvent w i) := by
  rw [← inner_lift hp,lifts hp,lifts hp]
  rfl

theorem at_center (hp : ∀ i, 0 < p i) (z : view p x) :
    ∑ i, p i*atEvent z i=0 := by
  rw [← lift_center hp,lifts hp]
  exact z.property.1

theorem at_factors (z : view p x) : FactorsThrough (atEvent z) x :=
  z.property.2

theorem lift_factor (hp : ∀ i, 0<p i) {w : Ω → ℝ}
    (h : ∑ i, p i*w i=0) (e : FactorsThrough w x) :
    ∃ z : view p x, atEvent z=w := by
  have f : liftCol p w ∈ view p x := by
    refine ⟨(lift_center hp w).mpr h,fun i j hij => ?_⟩
    dsimp only
    rw [at_lift hp,at_lift hp,e hij]
  exact ⟨⟨_,f⟩,funext fun i => at_lift hp _ i⟩

theorem signal_act (R : Ax m) (u : Frame (view p x) m) (i : Ω) (j : Fin m) :
    signal (act R u) i j=∑ k, R j k * signal u i k := by
  simp only [signal,atEvent,act,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,sum_div,mul_div_assoc]

theorem span_vanish {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : Frame E m} (hu : Orthonormal ℝ u) {z : E}
    (mem : z ∈ Submodule.span ℝ (Set.range u)) : proj u z=z := by
  induction mem using Submodule.span_induction with
  | mem x h => obtain ⟨j,rfl⟩ := h;exact proj_frame hu j
  | zero => simp [proj]
  | add a b _ _ ha hb =>
      rw [show proj u (a+b) = proj u a+proj u b by
        simp only [proj,inner_add_right,add_smul,sum_add_distrib],ha,hb]
  | smul r a _ ha =>
      rw [show proj u (r • a) = r • proj u a by
        simp only [proj,real_inner_smul_right,smul_sum,smul_smul],ha]

theorem all_class_functions [Nonempty Ω] [Fintype A] (hp : ∀ i, 0<p i)
    {lab : Ω → A} (onto : Surjective lab) (size : Fintype.card A=m+1)
    {u : Frame (view p x) m} (white : Orthonormal ℝ u) (known : FactorsThrough (signal u) lab)
    (z : view p x) (e : FactorsThrough (atEvent z) lab) :
    proj u z=z := by
  let a (i : Fin m) := (u i).val
  have ha : Orthonormal ℝ a := white.comp_linearIsometry (view p x).subtypeₗᵢ
  have hs : Submodule.span ℝ (Set.range a) = view p lab := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact ⟨(u j).property.1, fun _ _ q => congrFun (known q) j⟩
    · rw [finrank_span_eq_card ha.linearIndependent,Fintype.card_fin]
      have := dim_view hp onto
      omega
  have h := span_vanish ha (z:=z.val) (by rw [hs]; exact ⟨z.property.1,e⟩)
  apply Subtype.ext
  simp only [proj,Submodule.coe_sum,Submodule.coe_smul_of_tower]
  exact h

end
end Relations
