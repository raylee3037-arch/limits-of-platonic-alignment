import Fixed

/-! Cost of choosing a single rotation across time and environment.
The nonnegative-law adaptations of 003/004 allow disjoint group supports. -/
namespace Platonic
noncomputable section
open Approx Align Finset
open scoped InnerProductSpace Classical
variable {S G : Type} [Fintype S] {p : S → ℝ} {m : ℕ}

theorem lift_nn {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) (u v : S → ℝ) :
    ⟪liftCol p u, liftCol p v⟫_ℝ = ∑ s, p s * (u s * v s) := by
  rw [inner_coords]
  apply sum_congr rfl
  intro s _
  change Real.sqrt (p s) * u s * (Real.sqrt (p s) * v s) = _
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hp s)]

theorem cov_nn (hp : ∀ s, 0 ≤ p s) (f g : S → Vec m) (a b : Vec m) :
    ⟪covarianceMap p f g a,b⟫_ℝ = ∑ s, p s * (⟪f s,a⟫_ℝ * ⟪g s,b⟫_ℝ) := by
  rw [covarianceMap,LinearMap.comp_apply,LinearMap.adjoint_inner_left,
    synth_columns,synth_columns,lift_nn hp]

theorem nn_corr (hp : ∀ s, 0 ≤ p s) (f g : S → Vec m) (Q : Rotation m) :
    (∑ s, p s * ⟪f s,Q (g s)⟫_ℝ) =
      ∑ i, ⟪covarianceMap p f g (axes m i),Q.symm (axes m i)⟫_ℝ := by
  simp only [cov_nn hp,← Q.inner_map_eq_flip,axes,EuclideanSpace.inner_basisFun_real]
  rw [sum_comm]
  simp only [inner_coords,mul_sum]

theorem nn_cost (hp : ∀ s, 0 ≤ p s) (f g : S → Vec m) (Q : Rotation m) :
    err p f (Q ∘ g) = (∑ s, p s * ‖f s‖^2) + (∑ s, p s * ‖g s‖^2) -
      2 * ∑ i, ⟪covarianceMap p f g (axes m i),Q.symm (axes m i)⟫_ℝ := by
  rw [← nn_corr hp f g Q]
  simp only [err,Function.comp_apply,norm_sub_sq_real,Q.norm_map,mul_add,mul_sub,
    mul_left_comm (p _) 2,sum_add_distrib,sum_sub_distrib,← mul_sum]
  ring

theorem nn_bound (hp : ∀ s, 0 ≤ p s) (f g : S → Vec m) (Q : Rotation m) :
    fixedFloor p f g ≤ err p f (Q ∘ g) := by
  rw [nn_cost hp,fixedFloor]
  have h := ky_upper (covarianceMap p f g) (axes m).orthonormal
    ((axes m).orthonormal.comp_linearIsometryEquiv Q.symm)
  simp only [Function.comp_apply] at h
  linarith only [h]

theorem nn_attain (hp : ∀ s, 0 ≤ p s) (f g : S → Vec m) :
    ∃ Q : Rotation m, err p f (Q ∘ g) = fixedFloor p f g := by
  obtain ⟨v,hv,e⟩ := support_attain (covarianceMap p f g) (by simp [Vec])
  have hg (i j : Fin m) : ⟪v i,v j⟫_ℝ = ⟪axes m i,axes m j⟫_ℝ := by
    rw [orthonormal_iff_ite.mp hv,orthonormal_iff_ite.mp (axes m).orthonormal]
  obtain ⟨Q,hQ⟩ := (rotation_iff_gram _ _).mpr hg
  refine ⟨Q.symm,?_⟩
  rw [nn_cost hp,fixedFloor,← e]
  simp only [LinearIsometryEquiv.symm_symm,hQ]

variable [Fintype G] {w : G → ℝ} {q : G → S → ℝ}

def mix (w : G → ℝ) (q : G → S → ℝ) (s : S) := ∑ a, w a * q a s

omit [Fintype S] in
theorem mix_nn (hw : ∀ a, 0 ≤ w a) (hq : ∀ a s, 0 ≤ q a s) (s : S) :
    0 ≤ mix w q s := sum_nonneg fun a _ => mul_nonneg (hw a) (hq a s)

theorem mix_sum (w : G → ℝ) (q : G → S → ℝ) (a : S → ℝ) :
    ∑ s, mix w q s * a s = ∑ g, w g * ∑ s, q g s * a s := by
  simp only [mix,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem mix_err (w : G → ℝ) (q : G → S → ℝ) (f g : S → Vec m) :
    err (mix w q) f g = ∑ a, w a * err (q a) f g :=
  mix_sum w q fun s => ‖f s-g s‖^2

def charge (w : G → ℝ) (q : G → S → ℝ) (f g : S → Vec m) :=
  2 * ((∑ a, w a * ky (covarianceMap (q a) f g) m) -
    ky (covarianceMap (mix w q) f g) m)

theorem pooling (w : G → ℝ) (q : G → S → ℝ) (f g : S → Vec m) :
    fixedFloor (mix w q) f g - (∑ a, w a * fixedFloor (q a) f g) =
      charge w q f g := by
  unfold fixedFloor charge
  rw [mix_sum w q (fun s => ‖f s‖^2),mix_sum w q (fun s => ‖g s‖^2)]
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,mul_left_comm (w _) 2,← mul_sum]
  ring

theorem gap_sum (hw : ∀ a, 0 ≤ w a) (hq : ∀ a s, 0 ≤ q a s)
    (f g : S → Vec m) :
    ∃ Q : Rotation m, charge w q f g =
      ∑ a, w a * (err (q a) f (Q ∘ g) - fixedFloor (q a) f g) := by
  obtain ⟨Q,hQ⟩ := nn_attain (mix_nn hw hq) f g
  refine ⟨Q,?_⟩
  rw [← pooling,← hQ,mix_err]
  simp only [mul_sub,sum_sub_distrib]

theorem charge_nn (hw : ∀ a, 0 ≤ w a) (hq : ∀ a s, 0 ≤ q a s)
    (f g : S → Vec m) : 0 ≤ charge w q f g := by
  obtain ⟨Q,h⟩ := gap_sum hw hq f g
  rw [h]
  exact sum_nonneg fun a _ => mul_nonneg (hw a) (sub_nonneg.mpr (nn_bound (hq a) _ _ _))

theorem zero_charge_iff (hw : ∀ a, 0 < w a) (hq : ∀ a s, 0 ≤ q a s)
    (f g : S → Vec m) :
    charge w q f g = 0 ↔ ∃ Q : Rotation m, ∀ a,
      err (q a) f (Q ∘ g) = fixedFloor (q a) f g := by
  have we : ∀ a, 0 ≤ w a := fun a => (hw a).le
  constructor
  · intro h
    obtain ⟨Q,u⟩ := gap_sum we hq f g
    rw [u] at h
    have hz := (sum_eq_zero_iff_of_nonneg (fun a _ =>
      mul_nonneg (we a) (sub_nonneg.mpr (nn_bound (hq a) f g Q)))).mp h
    exact ⟨Q,fun a => sub_eq_zero.mp ((mul_eq_zero.mp (hz a (mem_univ _))).resolve_left
      (hw a).ne')⟩
  rintro ⟨Q,u⟩
  have h := nn_bound (mix_nn we hq) f g Q
  rw [mix_err] at h
  simp only [u] at h
  exact le_antisymm (by rw [← pooling];exact sub_nonpos.mpr h) (charge_nn we hq f g)

theorem scalar_flip {x : ℝ} (e : x^2=1) :
    max ((1-x)^2) ((1+x)^2) = 4 ∧ ((1-x)^2+(1+x)^2)/2 = 2 := by
  have h : (x-1)*(x+1)=0 := by linarith
  rcases mul_eq_zero.mp h with a|b
  · rw [sub_eq_zero.mp a]
    norm_num
  · rw [show x = -1 by linarith]
    norm_num

end
end Platonic
