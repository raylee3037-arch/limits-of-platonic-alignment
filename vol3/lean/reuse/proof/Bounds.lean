import Reuse

/-! From calibrated scalar readouts to least-squares fits on common positive
rays. Algebraic foundations of both kinds of exclusion used for the data. -/
namespace StableViews
noncomputable section
open scoped InnerProductSpace
open Finset
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem complete_square (v h : F) {t : ℝ} (ht : 0 ≤ t) (c : ℝ) :
    ‖t • v - h‖ ^ 2 = (t * ‖v‖ - c * ‖h‖)^2 + (1-c^2) * ‖h‖^2 +
      2*t*(c*‖v‖*‖h‖ - ⟪v,h⟫_ℝ) := by
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,real_inner_smul_left]
  ring

theorem least_squares_iff (v h : F) (hh : h ≠ 0) {c : ℝ} (hc : 0 < c) :
    (v ≠ 0 ∧ c*‖v‖*‖h‖ ≤ ⟪v,h⟫_ℝ) ↔
      ∃ t : ℝ, 0 < t ∧ ‖t • v - h‖^2 ≤ (1-c^2)*‖h‖^2 := by
  constructor
  · rintro ⟨hv,hc'⟩
    let t := c*‖h‖/‖v‖
    have ht : 0 < t := div_pos (mul_pos hc (norm_pos_iff.mpr hh)) (norm_pos_iff.mpr hv)
    have he : t * ‖v‖ = c * ‖h‖ := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)
    refine ⟨t,ht,?_⟩
    rw [complete_square v h ht.le c,he,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (sub_nonpos.mpr hc'))
  rintro ⟨t,ht,he⟩
  have hv : v ≠ 0 := by
    intro hv
    rw [hv,smul_zero,zero_sub,norm_neg] at he
    nlinarith [mul_pos (sq_pos_of_pos hc) (sq_pos_of_pos (norm_pos_iff.mpr hh))]
  rw [complete_square v h ht.le c] at he
  refine ⟨hv,?_⟩
  by_contra! bad
  have hp := mul_pos (show 0 < 2*t by positivity) (sub_pos.mpr bad)
  linarith [sq_nonneg (t*‖v‖ - c*‖h‖)]

theorem readout_fit_iff (v h : F) (hh : h ≠ 0) {ε : ℝ} (hε : ε < 2) :
    (v ≠ 0 ∧ ‖unitOut v - unitOut h‖ ^ 2 ≤ ε) ↔
    ∃ t : ℝ, 0 < t ∧ ‖t • v - h‖^2 ≤ (1-(1-ε/2)^2)*‖h‖^2 := by
  rw [← least_squares_iff v h hh (show 0 < 1 - ε/2 by linarith)]
  apply and_congr_right
  intro hv
  rw [unitOut_error hv (unitOut_norm hh),unitOut,real_inner_smul_right,inv_mul_eq_div,
    le_div_iff₀ (norm_pos_iff.mpr hh)]

variable {E : Type} [AddCommGroup E] [Module ℝ E] {I J : Type}

def onRays (z : I → J → E) : Prop :=
  ∃ a : I → E, ∀ i e, ∃ t : ℝ, 0 < t ∧ z i e = t • a i

theorem simultaneous_fit_iff (X : I → J → E →ₗ[ℝ] F) (h : J → F)
    (hh : ∀ e, h e ≠ 0) {ε : ℝ} (hε : ε < 2) :
    (∃ a : I → E, ∀ i e, X i e (a i) ≠ 0 ∧
      ‖unitOut (X i e (a i)) - unitOut (h e)‖ ^ 2 ≤ ε) ↔
    ∃ z : I → J → E, onRays z ∧ ∀ i e,
      ‖X i e (z i e) - h e‖^2 ≤ (1-(1-ε/2)^2)*‖h e‖^2 := by
  classical
  constructor
  · rintro ⟨a,ha⟩
    have ht := fun i e => (readout_fit_iff _ _ (hh e) hε).mp (ha i e)
    let z := fun i e => (ht i e).choose • a i
    refine ⟨z,⟨a,fun i e => ⟨_,(ht i e).choose_spec.1,rfl⟩⟩,fun i e => ?_⟩
    unfold z
    rw [map_smul]
    exact (ht i e).choose_spec.2
  rintro ⟨z,⟨a,ha⟩,hz⟩
  refine ⟨a,fun i e => (readout_fit_iff _ _ (hh e) hε).mpr ?_⟩
  obtain ⟨t,ht,he⟩ := ha i e
  have H := hz i e
  rw [he,map_smul] at H
  exact ⟨t,ht,H⟩

theorem skew_zero {z : I → J → E} (hz : onRays z)
    (K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hk : ∀ x, K x x = 0) (i : I) (e f : J) :
    K (z i e) (z i f) = 0 := by
  obtain ⟨a,ha⟩ := hz
  obtain ⟨t,_,ht⟩ := ha i e
  obtain ⟨s,_,hs⟩ := ha i f
  rw [ht,hs,map_smul,map_smul,LinearMap.smul_apply,hk,smul_zero,smul_zero]

theorem rank_exclusion {A L : Type} [Fintype L]
    (X : I → J → E →ₗ[ℝ] F) (Y : J → A → F) {ε : ℝ} (hε : ε < 2)
    (i : L → I) (e : L → J) (w : L → ℝ) (hw : ∀ l, 0 ≤ w l)
    (K : (I → J → E) → ℝ) (hk : ∀ z, onRays z → K z = 0)
    (positive : ∀ b, (∀ j, Y j b ≠ 0) → ∀ z : I → J → E, 0 < K z +
      ∑ l, w l * (‖X (i l) (e l) (z (i l) (e l)) - Y (e l) b‖ ^ 2 -
        (1-(1-ε/2)^2)*‖Y (e l) b‖^2)) :
    ¬ ∃ (a : I → E) (b : A), (∀ j, Y j b ≠ 0) ∧ ∀ k j, X k j (a k) ≠ 0 ∧
      ‖unitOut (X k j (a k)) - unitOut (Y j b)‖ ^ 2 ≤ ε := by
  rintro ⟨a,b,hb,h⟩
  obtain ⟨z,hz,good⟩ := (simultaneous_fit_iff X (fun j => Y j b) hb hε).mp ⟨a,h⟩
  have H := positive b hb z
  rw [hk z hz,zero_add] at H
  refine H.not_ge (sum_nonpos fun l _ => mul_nonpos_of_nonneg_of_nonpos (hw l) ?_)
  exact sub_nonpos.mpr (good (i l) (e l))

/-- If an oriented unit target meets every local requirement, every
nonnegative linear combination must have this support-function bound. -/
theorem supporting_sum [Fintype I] (v : I → F) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    {h : F} (hh : ‖h‖ = 1) {c : ℝ} (hv : ∀ i, c * ‖v i‖ ≤ ⟪v i,h⟫_ℝ) :
    c * (∑ i, a i * ‖v i‖) ≤ ‖∑ i, a i • v i‖ := by
  calc
    _ ≤ ⟪∑ i, a i • v i,h⟫_ℝ := by
      rw [sum_inner,Finset.mul_sum]
      apply sum_le_sum
      intro i _
      rw [real_inner_smul_left,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hv i) (ha i)
    _ ≤ ‖∑ i, a i • v i‖ * ‖h‖ := real_inner_le_norm _ _
    _ = _ := by rw [hh,mul_one]

theorem free_quadratic [Fintype I] (v : I → F) (a l : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hl : ∀ i, l i ≤ ‖v i‖)
    {h : F} (hh : ‖h‖ = 1) {c : ℝ} (hc : 0 ≤ c)
    (hv : ∀ i, c * ‖v i‖ ≤ ⟪v i,h⟫_ℝ) :
    c^2 * (2 * (∑ i, a i * l i) - 1) ≤ ‖∑ i, a i • v i‖^2 := by
  let d := ∑ i, a i * ‖v i‖
  have bound : ∑ i, a i * l i ≤ d :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hl i) (ha i)
  have hd : 0 ≤ d := sum_nonneg fun i _ => mul_nonneg (ha i) (norm_nonneg _)
  have hq : 2 * (∑ i, a i * l i) - 1 ≤ d^2 := by nlinarith [sq_nonneg (d-1)]
  calc
    _ ≤ c^2 * d^2 := mul_le_mul_of_nonneg_left hq (sq_nonneg _)
    _ = (c*d)^2 := (mul_pow _ _ _).symm
    _ ≤ _ := (sq_le_sq₀ (mul_nonneg hc hd) (norm_nonneg _)).mpr
      (supporting_sum v a ha hh hv)

/-- Consequence of a positive 2x2 block form, with the reference norm one. -/
theorem minorant_from_block {l d : ℝ} (hd : 0 ≤ d)
    (hb : ∀ t : ℝ, 0 ≤ t^2 + 2*t*l + d^2) : l ≤ d := by
  by_contra! h
  nlinarith [hb (-l)]

theorem ratio_inequality (r : ℝ) (hr : 0 < r) : 2 ≤ r + r⁻¹ := by
  apply le_of_mul_le_mul_left _ hr
  rw [mul_add,mul_inv_cancel₀ hr.ne']
  nlinarith [sq_nonneg (r-1)]

theorem sharpened_product {x y a b : ℝ} (ha : a ≤ x) (hb : b ≤ y) :
    2*a + 2*b - 2 - (x^2 + y^2)/2 ≤ x*y := by
  nlinarith [sq_nonneg (x+y-2)]

/-- A test for robust transfer under a relative quadratic-form envelope.
Here a and b denote two positive rescalings of the same proposed directions. -/
theorem angle_test {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) {c : ℝ} (hc : 0 < c) :
    c * ‖x‖ * ‖y‖ ≤ ⟪x,y⟫_ℝ ↔
    ∃ t : ℝ, 0 < t ∧ (1+c) * ‖x - t • y‖^2 ≤ (1-c) * ‖x + t • y‖^2 := by
  have identity : ∀ t : ℝ, 0 < t →
      (1+c) * ‖x - t • y‖^2 - (1-c) * ‖x + t • y‖^2 =
      2*c*(‖x‖-t*‖y‖)^2 + 4*t*(c*‖x‖*‖y‖ - ⟪x,y⟫_ℝ) := by
    intro t ht
    rw [norm_sub_sq_real,norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos ht,
      real_inner_smul_right]
    ring
  constructor
  · intro h
    let t := ‖x‖ / ‖y‖
    have ht := div_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
    have eq : t * ‖y‖ = ‖x‖ := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy)
    refine ⟨t,ht,sub_nonpos.mp ?_⟩
    rw [identity t ht,eq,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (by norm_num) ht).le (sub_nonpos.mpr h)
  rintro ⟨t,ht,h⟩
  by_contra! bad
  have hpos := add_pos_of_nonneg_of_pos
    (show 0 ≤ 2*c*(‖x‖-t*‖y‖)^2 by positivity)
    (mul_pos (show 0 < 4*t by positivity) (sub_pos.mpr bad))
  rw [← identity t ht] at hpos
  exact hpos.not_ge (sub_nonpos.mpr h)

theorem bounded_angle_transfer {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {x y : F} {u v : G} (hx : x ≠ 0) (hy : y ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    {c d L U : ℝ} (hc : 0 < c) (hd : 0 < d) (hd' : d ≤ 1) (hU : 0 ≤ U)
    (ratio : (1+d)*U*(1-c) ≤ (1-d)*L*(1+c))
    (upper : ∀ t : ℝ, 0 < t → ‖u - t • v‖^2 ≤ U * ‖x - t • y‖^2)
    (lower : ∀ t : ℝ, 0 < t → L * ‖x + t • y‖^2 ≤ ‖u + t • v‖^2)
    (ok : c * ‖x‖ * ‖y‖ ≤ ⟪x,y⟫_ℝ) :
    d * ‖u‖ * ‖v‖ ≤ ⟪u,v⟫_ℝ := by
  obtain ⟨t,ht,hw⟩ := (angle_test hx hy hc).mp ok
  apply (angle_test hu hv hd).mpr
  refine ⟨t,ht,?_⟩
  have hf := mul_le_mul_of_nonneg_left hw (show 0 ≤ (1+d)*U by positivity)
  have hr := mul_le_mul_of_nonneg_right ratio (sq_nonneg ‖x + t • y‖)
  apply le_trans (mul_le_mul_of_nonneg_left (upper t ht) (show 0 ≤ 1+d by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left (lower t ht) (sub_nonneg.mpr hd'))
  apply le_of_mul_le_mul_left _ (show 0 < 1 + c by positivity)
  linarith only [hf,hr]

/-- The off-diagonal term in the unit-sensor obstruction. -/
theorem same_ray_cost (X Y : E →ₗ[ℝ] F) {x y : E}
    (hx : ‖X x‖ = 1) (hy : ‖Y y‖ = 1)
    (link : ∃ t : ℝ, 0 < t ∧ y = t • x) {r s : ℝ} (hr : 0 < r) (hs : 1 ≤ r*s) :
    2 ≤ r*⟪X x,X y⟫_ℝ + s*⟪Y x,Y y⟫_ℝ := by
  obtain ⟨t,ht,he⟩ := link
  have h₁ : ⟪X x,X y⟫_ℝ = t := by
    rw [he,map_smul,real_inner_smul_right,real_inner_self_eq_norm_sq,hx,one_pow,mul_one]
  have h₂ : ⟪Y x,Y y⟫_ℝ = t⁻¹ := by
    have e : x = t⁻¹ • y := by rw [he,inv_smul_smul₀ ht.ne']
    rw [e,map_smul,real_inner_smul_left,real_inner_self_eq_norm_sq,hy,one_pow,mul_one]
  rw [h₁,h₂]
  refine (ratio_inequality _ (mul_pos hr ht)).trans (add_le_add le_rfl ?_)
  rw [mul_inv]
  exact mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ hr).mpr (by rwa [mul_comm])) (inv_pos.mpr ht).le

end
end StableViews

#print axioms StableViews.complete_square
#print axioms StableViews.least_squares_iff
#print axioms StableViews.readout_fit_iff
#print axioms StableViews.simultaneous_fit_iff
#print axioms StableViews.skew_zero
#print axioms StableViews.rank_exclusion
#print axioms StableViews.supporting_sum
#print axioms StableViews.free_quadratic
#print axioms StableViews.minorant_from_block
#print axioms StableViews.ratio_inequality
#print axioms StableViews.sharpened_product
#print axioms StableViews.angle_test
#print axioms StableViews.bounded_angle_transfer
#print axioms StableViews.same_ray_cost
