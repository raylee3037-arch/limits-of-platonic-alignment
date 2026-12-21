import Directional

/-! Change only a global orthogonal map. This is the Procrustes problem
for two fixed encodings. Centering and whitening are optional here. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
variable {S : Type} [Fintype S] {p : S → ℝ} {m : ℕ}

def covarianceMap (p : S → ℝ) (f g : S → Vec m) : Vec m →ₗ[ℝ] Vec m :=
  (synth (cols p g)).adjoint.comp (synth (cols p f))

theorem synth_columns (p : S → ℝ) (f : S → Vec m) (a : Vec m) :
    synth (cols p f) a = liftCol p (fun s => ⟪f s,a⟫_ℝ) := by
  ext s
  rw [synth_apply,WithLp.ofLp_sum,Finset.sum_apply]
  change ∑ i, a i * cols p f i s = √(p s) * ⟪f s,a⟫_ℝ
  rw [inner_coords,mul_sum]
  apply sum_congr rfl
  intro i _
  change a i * (√(p s) * f s i) = _
  ring

theorem covariance_eval (hp : ∀ s, 0 < p s) (f g : S → Vec m) (a b : Vec m) :
    ⟪covarianceMap p f g a,b⟫_ℝ = ∑ s, p s * (⟪f s,a⟫_ℝ * ⟪g s,b⟫_ℝ) := by
  rw [covarianceMap,LinearMap.comp_apply,LinearMap.adjoint_inner_left,
    synth_columns,synth_columns,inner_lift hp]

theorem covariance_entry (hp : ∀ s, 0 < p s) (f g : S → Vec m) (i j : Fin m) :
    ⟪covarianceMap p f g (axes m i),axes m j⟫_ℝ = ∑ s, p s * (f s i * g s j) := by
  simp only [covariance_eval hp,axes,EuclideanSpace.inner_basisFun_real]

theorem fixed_corr (hp : ∀ s, 0 < p s) (f g : S → Vec m) (Q : Rotation m) :
    (∑ s, p s * ⟪f s,Q (g s)⟫_ℝ) =
      ∑ i, ⟪covarianceMap p f g (axes m i),Q.symm (axes m i)⟫_ℝ := by
  simp only [covariance_eval hp,← Q.inner_map_eq_flip,axes,EuclideanSpace.inner_basisFun_real]
  rw [sum_comm]
  simp only [inner_coords,mul_sum]

def fixedFloor (p : S → ℝ) (f g : S → Vec m) : ℝ :=
  (∑ s, p s * ‖f s‖^2) + (∑ s, p s * ‖g s‖^2) - 2 * ky (covarianceMap p f g) m

theorem fixed_cost (hp : ∀ s, 0 < p s) (f g : S → Vec m) (Q : Rotation m) :
    err p f (Q ∘ g) = (∑ s, p s * ‖f s‖^2) + (∑ s, p s * ‖g s‖^2) -
      2 * ∑ i, ⟪covarianceMap p f g (axes m i),Q.symm (axes m i)⟫_ℝ := by
  rw [← fixed_corr hp f g Q]
  simp only [err,Function.comp_apply,norm_sub_sq_real,Q.norm_map,mul_add,mul_sub,
    mul_left_comm (p _) 2,sum_add_distrib,sum_sub_distrib,← mul_sum]
  ring

theorem fixed_bound (hp : ∀ s, 0 < p s) (f g : S → Vec m) (Q : Rotation m) :
    fixedFloor p f g ≤ err p f (Q ∘ g) := by
  rw [fixed_cost hp,fixedFloor]
  have h := ky_upper (covarianceMap p f g) (axes m).orthonormal
    ((axes m).orthonormal.comp_linearIsometryEquiv Q.symm)
  simp only [Function.comp_apply] at h
  linarith only [h]

theorem fixed_attain (hp : ∀ s, 0 < p s) (f g : S → Vec m) :
    ∃ Q : Rotation m, err p f (Q ∘ g) = fixedFloor p f g := by
  obtain ⟨v,hv,e⟩ := support_attain (covarianceMap p f g) (by simp [Vec])
  have hg (i j : Fin m) : ⟪v i,v j⟫_ℝ = ⟪axes m i,axes m j⟫_ℝ := by
    rw [orthonormal_iff_ite.mp hv,orthonormal_iff_ite.mp (axes m).orthonormal]
  obtain ⟨Q,hQ⟩ := (rotation_iff_gram _ _).mpr hg
  refine ⟨Q.symm,?_⟩
  rw [fixed_cost hp,fixedFloor,← e]
  simp only [LinearIsometryEquiv.symm_symm,hQ]

theorem fixed_iff (hp : ∀ s, 0 < p s) (f g : S → Vec m) (b : ℝ) :
    (∃ Q : Rotation m, err p f (Q ∘ g) ≤ b) ↔ fixedFloor p f g ≤ b := by
  constructor
  · rintro ⟨Q,h⟩
    exact (fixed_bound hp f g Q).trans h
  · intro h
    obtain ⟨Q,e⟩ := fixed_attain hp f g
    exact ⟨Q,e.le.trans h⟩

end
end Approx
