import Coordinates

/-! Aggregate cross-cue contraction. Both spaces consist of centered
functions of one endpoint. A candidate has one unit column per task,
with a separate whitening constraint at each end. -/
namespace Relations
noncomputable section
open Finset Approx Align
open scoped InnerProductSpace Matrix

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ}

def proj (u : Frame E m) (x : E) := ∑ i, ⟪u i,x⟫_ℝ • u i
def off (u : Frame E m) (x : E) := x - proj u x
def Away (u : Frame E m) (x : E) := ∀ i, ⟪u i,x⟫_ℝ = 0
def unitSum (u : Frame E m) (x : E) := ∑ i, ⟪u i,x⟫_ℝ^2

def CrossClean (K : F →ₗ[ℝ] E) (u : Frame E m) (v : Frame F m) (s : Fin m → ℝ) :=
  ∀ j, K (v j) = s j • u j

def Dual (K : F →ₗ[ℝ] E) (L : E →ₗ[ℝ] F) := ∀ x y, ⟪x,K y⟫_ℝ=⟪L x,y⟫_ℝ

def Ceiling (K : F →ₗ[ℝ] E) (v : Frame F m) (r : ℝ) :=
  ∀ y, Away v y → ‖K y‖ ≤ r * ‖y‖

variable {u : Frame E m} {v : Frame F m} {s : Fin m → ℝ}
  {K : F →ₗ[ℝ] E} {L : E →ₗ[ℝ] F}

theorem dual_flip (p : Dual K L) : Dual L K := by
  intro x y
  rw [real_inner_comm,← p,real_inner_comm]

theorem proj_left (h : Orthonormal ℝ u) (x : E) (i : Fin m) :
    ⟪u i,proj u x⟫_ℝ=⟪u i,x⟫_ℝ := by
  simp [proj,inner_sum,real_inner_smul_right,orthonormal_iff_ite.mp h]

theorem proj_frame (h : Orthonormal ℝ u) (i : Fin m) : proj u (u i) = u i := by
  simp [proj,orthonormal_iff_ite.mp h,ite_smul]

theorem off_away (h : Orthonormal ℝ u) (x : E) : Away u (off u x) := by
  intro i
  rw [off,inner_sub_right,proj_left h,sub_self]

theorem proj_away {x : E} (e : Away u x) : proj u x = 0 := by
  unfold Away at e
  simp [proj,e]

theorem proj_power (x : E) : ⟪proj u x,x⟫_ℝ=unitSum u x := by
  simp only [proj,sum_inner,real_inner_smul_left,unitSum,pow_two]

theorem off_power (h : Orthonormal ℝ u) (x : E) :
    ‖off u x‖^2 = ‖x‖^2 - unitSum u x := by
  have e : ‖proj u x‖^2 = unitSum u x := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; unfold proj
    simp only [sum_inner,real_inner_smul_left,proj_left h,unitSum,pow_two]
  rw [off,norm_sub_sq_real,real_inner_comm (proj u x),proj_power,e]
  ring

theorem cross_off (dual : Dual K L) (clean : CrossClean L v u s)
    (hv : Orthonormal ℝ v) (y : F) : Away u (K (off v y)) := by
  intro i
  rw [dual,clean,real_inner_smul_left,off_away hv y i,mul_zero]

theorem synth_pyth (h : Orthonormal ℝ u) (b : Fin m → ℝ) {x : E} (e : Away u x) :
    ‖(∑ i, b i • u i)+x‖^2=(∑ i, b i^2)+‖x‖^2 := by
  have n : ‖∑ i, b i • u i‖^2=∑ i, b i^2 := by
    rw [← real_inner_self_eq_norm_sq,sum_inner]
    simp [inner_sum,real_inner_smul_left,real_inner_smul_right,
      orthonormal_iff_ite.mp h,pow_two]
  unfold Away at e
  rw [norm_add_sq_real,n]
  simp [sum_inner,real_inner_smul_left,e]

def nextCue (u : Frame E m) (K : F →ₗ[ℝ] E) (a b : ℝ) (x : E) (y : F) :=
  a • proj u x + b • K y

theorem next_split (clean : CrossClean K u v s) (a b : ℝ) (x : E) (y : F) :
    nextCue u K a b x y =
      (∑ i, (a*⟪u i,x⟫_ℝ+b*s i*⟪v i,y⟫_ℝ) • u i) + b • K (off v y) := by
  have h : K y = (∑ i, (s i*⟪v i,y⟫_ℝ) • u i)+ K (off v y) := by
    rw [off,map_sub,show K (proj v y) = ∑ i, (s i*⟪v i,y⟫_ℝ) • u i by
      unfold proj
      rw [map_sum]
      apply sum_congr rfl
      intro i _
      rw [map_smul,clean,smul_smul,mul_comm]]
    abel
  rw [nextCue,h,smul_add,← add_assoc]
  simp only [proj,smul_sum,smul_smul,← sum_add_distrib,add_smul,mul_assoc]

theorem next_sq (dual : Dual K L) (cl : CrossClean K u v s) (cr : CrossClean L v u s)
    (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) (a b : ℝ) (x : E) (y : F) :
    ‖nextCue u K a b x y‖^2 =
      (∑ i, (a*⟪u i,x⟫_ℝ+b*s i*⟪v i,y⟫_ℝ)^2) + b^2*‖K (off v y)‖^2 := by
  have e : Away u (b • K (off v y)) := by
    intro i
    rw [real_inner_smul_right,cross_off dual cr hv y i,mul_zero]
  rw [next_split cl,synth_pyth hu _ e,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

theorem next_inner (dual : Dual K L) (cl : CrossClean K u v s) (cr : CrossClean L v u s)
    (hv : Orthonormal ℝ v) (a b : ℝ) (x : E) (y : F) :
    ⟪nextCue u K a b x y,x⟫_ℝ =
      (∑ i, (a*⟪u i,x⟫_ℝ+b*s i*⟪v i,y⟫_ℝ)*⟪u i,x⟫_ℝ) +
      b*⟪K (off v y),off u x⟫_ℝ := by
  have e : ⟪K (off v y),proj u x⟫_ℝ=0 := by
    rw [real_inner_comm]
    have ha:=cross_off dual cr hv y
    unfold Away at ha
    simp [proj,sum_inner,real_inner_smul_left,ha]
  rw [next_split cl,inner_add_left,sum_inner,real_inner_smul_left]
  simp only [real_inner_smul_left]
  congr 2
  change ⟪K (off v y),x⟫_ℝ=⟪K (off v y),x-proj u x⟫_ℝ
  rw [inner_sub_right,e,sub_zero]

end
end Relations
