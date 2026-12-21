import Rival

/-! A finite competitor replaces a derivative argument. Any extra
readable component of the opposite target improves a faithful score. -/
namespace Relations
noncomputable section
open Finset
open scoped InnerProductSpace Matrix
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ}

theorem improve_angle {a b s d : ℝ} (ha : 0<a) (hb : 0<b) (hs : 0≤s) (hd : 0<d) :
    ∃ c t : ℝ, c^2+t^2=1 ∧ 2*(a+b*s) < a*(c^2+1)+2*b*(c*s+t*d) := by
  let t := b*d/(a+2*b*s+b*d)
  have den : 0<a+2*b*s+b*d := by positivity
  have ht : 0<t := by unfold t; positivity
  have low : t<1 := by
    unfold t
    rw [div_lt_iff₀ den,one_mul]
    linarith [mul_nonneg hb.le hs]
  have et : (a+2*b*s+b*d)*t=b*d := mul_div_cancel₀ _ den.ne'
  let c:=√(1-t^2)
  have z : 0≤c := Real.sqrt_nonneg _
  have eq : c^2=1-t^2 := Real.sq_sqrt (by nlinarith)
  have cz : c≤1 := by nlinarith [sq_nonneg t]
  have cl : 1-t^2≤c := by rw [← eq];nlinarith
  refine ⟨c,t,by linarith,?_⟩
  have e : (a+2*b*s)*t < 2*b*d := by nlinarith [mul_pos (mul_pos hb hd) ht,mul_pos hb hd]
  nlinarith only [congrArg (fun w => a*w) eq, mul_lt_mul_of_pos_right e ht,
    mul_le_mul_of_nonneg_left cl (mul_nonneg hb.le hs)]

variable {p : Game E F m}

theorem residual_unit (p : Game E F m) (i : Fin m)
    (bad : p.K (p.v i) ≠ p.s i • p.u i) :
    ∃ z : E, ‖z‖=1 ∧ Away p.u z ∧ 0<⟪z,p.K (p.v i)⟫_ℝ := by
  let r := p.K (p.v i)-p.s i • p.u i
  have h : 0<‖r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr bad)
  have o : Away p.u r := by
    intro j
    by_cases e : j=i
    · subst j; simp [r,inner_sub_right,p.angle,real_inner_smul_right,p.hu.norm_eq_one]
    · simp [r,inner_sub_right,p.angle,e,real_inner_smul_right,p.hu.2 e]
  have e : ⟪r,p.K (p.v i)⟫_ℝ = ‖r‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => rhs; unfold r
    rw [inner_sub_right,real_inner_smul_right,real_inner_comm (p.u i),o i,mul_zero,sub_zero]
  refine ⟨‖r‖⁻¹ • r,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']
  · intro j;rw [real_inner_smul_right,o j,mul_zero]
  · rw [real_inner_smul_left,e]
    positivity

theorem tilted {u : Frame E m} (h : Orthonormal ℝ u) {z : E}
    (hz : ‖z‖=1) (e : Away u z) {c t : ℝ} (a : c^2+t^2=1) (i : Fin m) :
    NewAt u i (c • u i+t • z) ∧ unitSum u (c • u i+t • z)=c^2 := by
  have w (j) : ⟪u j,c • u i+t • z⟫_ℝ = c*⟪u j,u i⟫_ℝ := by
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,e j,mul_zero,add_zero]
  refine ⟨⟨?_,fun j ne => by rw [w,h.2 ne,mul_zero]⟩,?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,norm_add_sq_real,real_inner_smul_left,
      real_inner_smul_right,e i,norm_smul,norm_smul,h.norm_eq_one,hz,Real.norm_eq_abs,
      Real.norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs]
    linarith
  · simp only [unitSum,w,mul_pow,← mul_sum]
    exact (congrArg (fun d => c^2*d) (direction_power h i)).trans (mul_one _)

theorem left_clean (q : NoRival p) : CrossClean p.K p.u p.v p.s := by
  intro i
  by_contra e
  obtain ⟨z,hz,az,pos⟩ := residual_unit p i e
  obtain ⟨c,t,h,up⟩ := improve_angle p.ha p.hb (p.hs i) pos
  obtain ⟨w,cap⟩ := tilted p.hu hz az h i
  have hq : 2*strength p i < rawRow p.u p.v p.K p.L p.a p.b (c • p.u i+t • z) (p.v i) := by
    rw [raw_expand,cap,direction_power p.hv,inner_add_left,real_inner_smul_left,
      real_inner_smul_left,p.angle,ite_eq_left rfl]
    exact up
  rw [left_unique q w hq.le,reference_row] at hq
  exact (lt_irrefl _ hq)

def reverseGame (p : Game E F m) : Game F E m where
  u:=p.v
  v:=p.u
  K:=p.L
  L:=p.K
  s:=p.s
  a:=p.a
  b:=p.b
  hu:=p.hv
  hv:=p.hu
  angle:=reverse_angle p
  dual:=dual_flip p.dual
  ha:=p.ha
  hb:=p.hb
  hs:=p.hs

theorem reverse_rival (q : NoRival p) : NoRival (reverseGame p) := by
  intro f g w e
  have a (j) : 2*strength p j ≤ rawRow p.u p.v p.K p.L p.a p.b (g j) (f j) := by
    rw [rawRow,add_comm]
    exact e j
  obtain ⟨A,h,r,l⟩ := q g f ⟨w.2,w.1⟩ a
  exact ⟨A,h,l,r⟩

theorem both_clean (q : NoRival p) : Isolated p :=
  ⟨left_clean q,left_clean (reverse_rival q)⟩

end
end Relations
