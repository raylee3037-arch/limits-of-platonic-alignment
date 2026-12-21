import Nonlinear

/-! The within-cue pairing law literally resamples the world conditional
on the current class. The resulting conditional mean is the active
projection, with no Gaussian or injectivity assumption. -/
namespace Relations
noncomputable section
open Finset Approx Align Function
open scoped InnerProductSpace Classical
variable {Ω X A : Type} [Fintype Ω] [Fintype A] {p : Ω → ℝ} {x : Ω → X}
  {l : Ω → A} {m : ℕ} {u : Frame (view p x) m}

def meanOn (p : Ω → ℝ) (l : Ω → A) (q : Ω → ℝ) (a : A) :=
  (∑ i with l i=a, p i*q i)/Align.mass p l a

theorem mean_test (hp : ∀ i, 0 < p i) (hl : Surjective l)
    (q z : Ω → ℝ) (f : FactorsThrough z l) :
    ∑ i, p i*(meanOn p l q (l i) * z i) = ∑ i, p i*(q i*z i) := by
  obtain ⟨g,rfl⟩ := (factorsThrough_iff _).mp f
  simp only [comp_apply]
  rw [← push_sum p l (fun a => meanOn p l q a * g a)]
  rw [← sum_fiberwise univ l (fun i => p i*(q i*g (l i)))]
  apply sum_congr rfl
  intro a _
  rw [← mul_assoc,meanOn,mul_div_cancel₀ _ (mass_pos hp hl a).ne',sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2,mul_assoc]

theorem mean_total (hp : ∀ i, 0 < p i) (hl : Surjective l) (q : Ω → ℝ) :
    ∑ i, p i*meanOn p l q (l i) = ∑ i, p i*q i := by
  simpa only [mul_one] using mean_test hp hl q (fun _ => 1) (fun _ _ _ => rfl)

variable [Nonempty Ω]

theorem mean_off (hp : ∀ i, 0 < p i) (hl : Surjective l) (sz : Fintype.card A=m+1)
    (read : FactorsThrough l x) (hu : Orthonormal ℝ u) (known : FactorsThrough (signal u) l)
    (w : view p x) (a : A) : meanOn p l (atEvent (off u w)) a = 0 := by
  let d := off u w
  let z (i : Ω) := meanOn p l (atEvent d) (l i)
  have e : FactorsThrough z l := fun _ _ h => congrArg (meanOn p l (atEvent d)) h
  have f : FactorsThrough z x := fun _ _ h => e (read h)
  have hz : (∑ i, p i*z i)=0 := (mean_total hp hl (atEvent d)).trans (at_center hp d)
  obtain ⟨v,hv⟩ := lift_factor hp hz f
  have vv := all_class_functions hp hl sz hu known v (hv.symm ▸ e)
  have g : ⟪d,v⟫_ℝ=0 := by
    rw [← vv,real_inner_comm,proj,sum_inner]
    apply sum_eq_zero
    intro j _
    rw [real_inner_smul_left,show ⟪u j,d⟫_ℝ=0 from off_away hu w j,mul_zero]
  have s : (∑ i, p i*z i^2) = 0 := by
    rw [at_inner hp,hv] at g
    simp only [pow_two]
    exact (mean_test hp hl (atEvent d) z e).trans g
  obtain ⟨i,rfl⟩ := hl a
  have z0 := all_zero (z:=fun t => p t*z t^2)
    (fun t => mul_nonneg (hp t).le (sq_nonneg _)) s.le i
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z0).resolve_left (hp i).ne')

theorem class_proj (hp : ∀ i, 0 < p i) (hl : Surjective l) (sz : Fintype.card A=m+1)
    (read : FactorsThrough l x) (hu : Orthonormal ℝ u) (known : FactorsThrough (signal u) l)
    (w : view p x) (i : Ω) :
    meanOn p l (atEvent w) (l i)=atEvent (proj u w) i := by
  have e : FactorsThrough (atEvent (proj u w)) l := by
    have h : proj u w=∑ j, ⟪u j,w⟫_ℝ • u j := rfl
    intro a b t
    simp only [h,atEvent,Submodule.coe_sum,Submodule.coe_smul_of_tower,
      WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,
      sum_div,mul_div_assoc]
    exact sum_congr rfl fun j _ => congrArg (⟪u j,w⟫_ℝ * ·) (congrFun (known t) j)
  have g (k : Ω) : atEvent (off u w) k = atEvent w k - atEvent (proj u w) k := by
    simp [atEvent,off,sub_div]
  have z := mean_off hp hl sz read hu known w (l i)
  unfold meanOn at *
  have d : (∑ k with l k=l i, p k*atEvent (proj u w) k) =
      Align.mass p l (l i)*atEvent (proj u w) i := by
    rw [Align.mass,sum_mul]
    exact sum_congr rfl fun k hk => congrArg (p k * ·) (e (mem_filter.mp hk).2)
  simp only [g,mul_sub,sum_sub_distrib,d,sub_div] at z
  rw [mul_div_cancel_left₀ _ (mass_pos hp hl _).ne'] at z
  exact sub_eq_zero.mp z

end
end Relations
