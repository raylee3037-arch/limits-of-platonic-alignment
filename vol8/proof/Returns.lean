import Exposure

/-! Bounds for a paired input, in unaveraged units. The first is the
identity-predictor correlation, the second dominates every square head. -/
namespace Relations
noncomputable section
open Finset Approx
open scoped InnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ}

def rawRow (u : Frame E m) (v : Frame F m) (K : F →ₗ[ℝ] E) (L : E →ₗ[ℝ] F)
    (a b : ℝ) (x : E) (y : F) :=
  ⟪nextCue u K a b x y,x⟫_ℝ + ⟪nextCue v L a b y x,y⟫_ℝ
def powerRow (u : Frame E m) (v : Frame F m) (K : F →ₗ[ℝ] E) (L : E →ₗ[ℝ] F)
    (a b : ℝ) (x : E) (y : F) :=
  ‖nextCue u K a b x y‖^2 + ‖nextCue v L a b y x‖^2

variable {u : Frame E m} {v : Frame F m} {s : Fin m → ℝ}
  {K : F →ₗ[ℝ] E} {L : E →ₗ[ℝ] F} {a b r : ℝ} {x : E} {y : F}

theorem bound_restore (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (hx : ‖x‖=1) (hy : ‖y‖=1) (w d : Fin m → ℝ) (c : ℝ) :
    boundRow u v w d c x y =
      (∑ i, boundCell (w i) (d i) 0 ⟪u i,x⟫_ℝ ⟪v i,y⟫_ℝ)+
        c*(‖off u x‖^2 + ‖off v y‖^2) := by
  rw [off_power hu,off_power hv,hx,hy,one_pow]
  have h (i) : boundCell (w i) (d i) c ⟪u i,x⟫_ℝ ⟪v i,y⟫_ℝ =
      boundCell (w i) (d i) 0 ⟪u i,x⟫_ℝ ⟪v i,y⟫_ℝ -
        c*(⟪u i,x⟫_ℝ^2+⟪v i,y⟫_ℝ^2) := by unfold boundCell;ring
  simp only [boundRow,h,unitSum,sum_sub_distrib,← mul_sum,sum_add_distrib]
  ring

theorem raw_bound (dual : Dual K L) (cl : CrossClean K u v s) (cr : CrossClean L v u s)
    (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) (hb : 0 ≤ b)
    (hr : 0≤r) (cap : Ceiling K v r) (hx : ‖x‖=1) (hy : ‖y‖=1) (a : ℝ) :
    rawRow u v K L a b x y ≤ boundRow u v (fun i => a+b*s i) (fun i => b*s i) (b*r) x y := by
  rw [bound_restore hu hv hx hy,rawRow,next_inner dual cl cr hv,
    next_inner (dual_flip dual) cr cl hu,add_add_add_comm,← sum_add_distrib]
  apply add_le_add
  · exact le_of_eq (sum_congr rfl fun i _ => by unfold boundCell; ring)
  · have t := cap (off v y) (off_away hv y)
    have e := (bound_inner (K (off v y)) (off u x)).trans
      (mul_le_mul_of_nonneg_right t (norm_nonneg _))
    rw [← dual,real_inner_comm (K (off v y))]
    nlinarith only [mul_le_mul_of_nonneg_left e hb,
      mul_nonneg (mul_nonneg hb hr) (sq_nonneg (‖off u x‖-‖off v y‖))]

theorem power_bound (dual : Dual K L) (cl : CrossClean K u v s) (cr : CrossClean L v u s)
    (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) (cap : Ceiling K v r) (cap' : Ceiling L u r)
    (hx : ‖x‖=1) (hy : ‖y‖=1) (a b : ℝ) :
    powerRow u v K L a b x y ≤
      boundRow u v (fun i => (a+b*s i)^2) (fun i => 2*a*b*s i) ((b*r)^2) x y := by
  rw [bound_restore hu hv hx hy,powerRow,next_sq dual cl cr hu hv,
    next_sq (dual_flip dual) cr cl hv hu,add_add_add_comm,← sum_add_distrib]
  apply add_le_add
  · exact le_of_eq (sum_congr rfl fun i _ => by unfold boundCell;ring)
  · have h := pow_le_pow_left₀ (norm_nonneg _) (cap _ (off_away hv y)) 2
    have h' := pow_le_pow_left₀ (norm_nonneg _) (cap' _ (off_away hu x)) 2
    nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg b),
      mul_le_mul_of_nonneg_left h' (sq_nonneg b)]

end
end Relations
