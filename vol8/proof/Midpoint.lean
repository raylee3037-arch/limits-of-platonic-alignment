import View
import Mathlib.Tactic.FieldSimp

/-! Two relations on the same objects. All costs in this file are sums
over the m output coordinates. Choose the gauge of the first target first.
The second is allowed any orthonormal frame in its plane. -/
namespace Relations
noncomputable section
open Finset Align Approx Module
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

structure Principal (u v : Fin m → E) (s : Fin m → ℝ) : Prop where
  left : Orthonormal ℝ u
  right : Orthonormal ℝ v
  nonneg : ∀ i, 0 ≤ s i
  cross : ∀ i j, ⟪u i,v j⟫_ℝ = if i=j then s i else 0

def halfCos (s : ℝ) := Real.sqrt ((1+s)/2)
def bisect (u v : Fin m → E) (s : Fin m → ℝ) (i : Fin m) :=
  (2*halfCos (s i))⁻¹ • (u i + v i)
def radius (s : Fin m → ℝ) := ∑ i, (2-2*halfCos (s i))
def fitCost (f g : Fin m → E) := ∑ i, ‖f i-g i‖^2
def RotFeasible (u v : Fin m → E) (r : ℝ) :=
  ∃ f w : Fin m → E, Orthonormal ℝ f ∧ Orthonormal ℝ w ∧
    (∀ i, w i ∈ Submodule.span ℝ (Set.range v)) ∧ fitCost f u ≤ r ∧ fitCost f w ≤ r

variable {u v w f : Fin m → E} {s : Fin m → ℝ}

theorem half_pos {a : ℝ} (h : 0≤a) : 0 < halfCos a := by
  unfold halfCos
  positivity

theorem half_sq {a : ℝ} (h : 0≤a) : halfCos a ^ 2 = (1+a)/2 :=
  Real.sq_sqrt (by positivity)

theorem bound_inner (x y : E) : ⟪x,y⟫_ℝ ≤ ‖x‖*‖y‖ := by
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  exact norm_inner_le_norm _ _

theorem cosine_cap (p : Principal u v s) (i : Fin m) : s i ≤ 1 := by
  simpa [p.cross,p.left.norm_eq_one,p.right.norm_eq_one] using
    (bound_inner (u i) (v i))

theorem sum_len (p : Principal u v s) (i : Fin m) :
    ‖u i+v i‖ = 2*halfCos (s i) := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by have := half_pos (p.nonneg i); positivity),
    norm_add_sq_real,p.left.norm_eq_one,p.right.norm_eq_one,p.cross,ite_eq_left rfl,mul_pow,
    half_sq (p.nonneg _)]
  ring

theorem mid_white (p : Principal u v s) : Orthonormal ℝ (bisect u v s) := by
  rw [orthonormal_iff_ite]
  intro i j
  by_cases h : i=j
  · subst j
    have hz : 0 < 2*halfCos (s i) := mul_pos (by norm_num) (half_pos (p.nonneg i))
    simp only [↓reduceIte,bisect,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hz),sum_len p,inv_mul_cancel₀ hz.ne',one_pow]
  · simp [bisect,h,Ne.symm h,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,orthonormal_iff_ite.mp p.left,orthonormal_iff_ite.mp p.right,
      real_inner_comm (u j) (v i),p.cross]

theorem mid_inner (p : Principal u v s) (i j : Fin m) :
    ⟪bisect u v s i,u j⟫_ℝ = (if i=j then halfCos (s i) else 0) ∧
    ⟪bisect u v s i,v j⟫_ℝ = (if i=j then halfCos (s i) else 0) := by
  by_cases h : i=j
  · subst j
    have b := half_pos (p.nonneg i)
    simp only [bisect,real_inner_smul_left,inner_add_left,real_inner_comm (u i) (v i),
      p.cross,↓reduceIte,real_inner_self_eq_norm_sq,p.left.norm_eq_one,
      p.right.norm_eq_one,one_pow]
    constructor <;> field_simp <;> linarith [half_sq (p.nonneg i)]
  · simp [bisect,h,Ne.symm h,inner_add_left,real_inner_smul_left,
      orthonormal_iff_ite.mp p.left,orthonormal_iff_ite.mp p.right,
      real_inner_comm (u j) (v i),p.cross]

theorem mid_cost (p : Principal u v s) :
    fitCost (bisect u v s) u = radius s ∧ fitCost (bisect u v s) v = radius s := by
  constructor <;> apply sum_congr rfl <;> intro i _
  · rw [norm_sub_sq_real,(mid_white p).norm_eq_one,p.left.norm_eq_one,
      (mid_inner p i i).1,ite_eq_left rfl]
    ring
  · rw [norm_sub_sq_real,(mid_white p).norm_eq_one,p.right.norm_eq_one,
      (mid_inner p i i).2,ite_eq_left rfl]
    ring

theorem within_angle (p : Principal u v s) (i : Fin m) {x : E}
    (h : x ∈ Submodule.span ℝ (Set.range v)) : ⟪u i,x⟫_ℝ = s i * ⟪v i,x⟫_ℝ := by
  induction h using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      simp only [p.cross,orthonormal_iff_ite.mp p.right]
      split <;> simp
  | zero => simp
  | add a b _ _ ha hb => rw [inner_add_right,inner_add_right,ha,hb,mul_add]
  | smul t a _ ha => rw [real_inner_smul_right,real_inner_smul_right,ha]; ring

theorem orbit_lower (p : Principal u v s) (hf : Orthonormal ℝ f) (hw : Orthonormal ℝ w)
    (hwv : ∀ i, w i ∈ Submodule.span ℝ (Set.range v)) :
    2 * radius s ≤ fitCost f u + fitCost f w := by
  unfold radius fitCost
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  have h₁ : ⟪u i,w i⟫_ℝ ≤ s i := by
    rw [within_angle p i (hwv i)]
    refine mul_le_of_le_one_right (p.nonneg i) ?_
    simpa [p.right.norm_eq_one,hw.norm_eq_one] using bound_inner (v i) (w i)
  have h₂ : ‖u i+w i‖ ≤ ‖u i+v i‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_add_sq_real,norm_add_sq_real,
      hw.norm_eq_one,p.right.norm_eq_one,p.cross,ite_eq_left rfl]
    linarith
  have h₃ := bound_inner (f i) (u i+w i)
  rw [hf.norm_eq_one,one_mul,inner_add_right] at h₃
  rw [sum_len p] at h₂
  rw [norm_sub_sq_real,norm_sub_sq_real,hf.norm_eq_one,p.left.norm_eq_one,hw.norm_eq_one]
  linarith

theorem rotation_radius_iff (p : Principal u v s) (r : ℝ) :
    RotFeasible u v r ↔ radius s ≤ r := by
  constructor
  · rintro ⟨f,w,hf,hw,hwv,a,b⟩
    linarith only [orbit_lower p hf hw hwv,a,b]
  · intro e
    exact ⟨bisect u v s,v,mid_white p,p.right,fun i => Submodule.subset_span ⟨i,rfl⟩,
      (mid_cost p).1.le.trans e,(mid_cost p).2.le.trans e⟩

end
end Relations
