import Stability
import CrossTask

/-! A self-adjoint paired-event transition. Here E uses the Frobenius
norm with both the cue and coordinate normalizations already included. -/
namespace Relations
noncomputable section
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →ₗ[ℝ] E} {p x y : ℝ} {f g u z h d : E}

theorem transfer_estimate (sym : Dual T T) (hp : 0≤p) (small : p≤1/32)
    (hx : 0≤x) (hy : 0≤y)
    (dec : f=g+u) (orth : ⟪g,u⟫_ℝ=0) (unit : ‖f‖^2=1)
    (tg : T g=(1-p) • g+z)
    (proj : ⟪g,z⟫_ℝ= -16*y^2) (rem : ‖z‖ ≤ x+3*y) (cap : ‖T u‖ ≤ 4*p*‖u‖) :
    ‖T f‖^2 ≤ envelope p x y ‖u‖ := by
  apply use_envelope hp small hx hy (norm_nonneg _)
  have gg : ‖g‖^2=1-‖u‖^2 := by
    rw [dec,norm_add_sq_real,orth] at unit
    linarith
  have gu : ⟪g,T u⟫_ℝ=⟪z,u⟫_ℝ := by
    rw [sym,tg,inner_add_left,real_inner_smul_left,orth,mul_zero,zero_add]
  have up : 0≤1-p := by linarith
  have zu : ⟪z,u⟫_ℝ ≤ (x+3*y)*‖u‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right rem (norm_nonneg _))
  have zt : ⟪z,T u⟫_ℝ ≤ (x+3*y)*(4*p*‖u‖) :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul rem cap (norm_nonneg _) (le_trans (norm_nonneg _) rem))
  rw [dec,map_add,tg,norm_add_sq_real,norm_add_sq_real,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg up,mul_pow,gg,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    proj,gu,transferBound]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) rem 2,
    pow_le_pow_left₀ (norm_nonneg _) cap 2,mul_le_mul_of_nonneg_left zu up,zt]

theorem gain_estimate (sym : Dual T T) (hp : 0≤p) (small : p≤1/32)
    (th : T h=(1-p) • h+d) (orth : ⟪h,d⟫_ℝ=0)
    (unit : ‖h‖^2=1) (move : ‖h+z‖^2=1)
    (energy : -2*p*‖z‖^2 ≤ ⟪z,T z⟫_ℝ)
    (price : ‖z‖^2 ≤ x^2) {a : ℝ} (ha : 0≤a) (scale : a^2=1+p^2)
    (tilt : x^2/a ≤ ⟪z,d⟫_ℝ) :
    (1-p)^2+9/5*x^2 ≤ ⟪h+z,T (h+z)⟫_ℝ^2 := by
  apply tilted_gain hp small ha scale
  rw [norm_add_sq_real,unit] at move
  have diag : ⟪h,T h⟫_ℝ=1-p := by
    rw [th,inner_add_right,orth,real_inner_smul_right,real_inner_self_eq_norm_sq,
      unit,mul_one,add_zero]
  have off : ⟪h,T z⟫_ℝ=(1-p)*⟪h,z⟫_ℝ+⟪z,d⟫_ℝ := by
    rw [sym,th,inner_add_left,real_inner_smul_left,real_inner_comm d]
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,diag,off,
    real_inner_comm (T h) z,← sym h z,off]
  have use : -(1+p)*x^2 ≤ -(1+p)*‖z‖^2 :=
    mul_le_mul_of_nonpos_left price (by linarith)
  have id : 2/a*x^2=2*(x^2/a) := by ring
  linarith only [energy,use,tilt,id,move,congrArg (p * ·) move]

end
end Relations
