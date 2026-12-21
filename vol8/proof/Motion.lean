import Secants
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A nonconstant infinitesimal motion produces a path violating every
quadratic lower bound on the orthogonal orbit. -/
namespace Relations
noncomputable section
open Matrix Filter NormedSpace
open scoped Matrix Topology
variable {C G : Type} {m : ℕ} {g : Bridges C G m}

theorem skew_orth {A : Ax m} (h : A+Aᵀ=0) (t : ℝ) :
    Orth (exp (t • A)) := by
  unfold Orth
  rw [← Matrix.exp_transpose,transpose_smul,← Matrix.exp_add_of_commute,
      ← smul_add,h,smul_zero,exp_zero]
  have q : Aᵀ= -A := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
  rw [q,smul_neg]
  exact (Commute.refl _).neg_right

open scoped Matrix.Norms.Operator in
theorem exp_velocity (A : Ax m) :
    Tendsto (fun t : ℝ => t⁻¹ • (exp (t • A)-1)) (𝓝[≠] 0) (𝓝 A) := by
  simpa only [zero_add,zero_smul,exp_zero,one_mul] using!
    (hasDerivAt_exp_smul_const A (0:ℝ)).tendsto_slope_zero

open scoped Matrix.Norms.Elementwise
variable [Fintype C] [Fintype G]

def QuadraticPin (c : C) (b : Bridges C G m) :=
  ∃ a : ℝ, 0 < a ∧ ∀ Q : C → Ax m, Q c=1 → (∀ i, Orth (Q i)) →
    a * ‖Q - fun _ => (1 : Ax m)‖^2 ≤ tension b Q

theorem quadratic_scaled {c : C} {a : ℝ} (h : ∀ Q : C → Ax m,
    Q c=1 → (∀ i, Orth (Q i)) → a * ‖Q - fun _ => (1 : Ax m)‖^2 ≤ tension g Q)
    {A : C → Ax m} (b : A c=0) (w : ∀ i, A i+(A i)ᵀ=0) {t : ℝ} (ht : t ≠ 0) :
    let Y := fun i => t⁻¹ • (exp (t • A i) - 1)
    a * ‖Y‖^2 ≤ tension g Y := by
  intro Y
  let Q := fun i => exp (t • A i)
  have l := h Q (by simp [Q,b]) (fun i => skew_orth (w i) t)
  have f : (fun i => 1 + t • Y i)=Q := by
    funext i
    simp only [Y,Q,smul_inv_smul₀ ht]
    abel
  have e : Q - (fun _ => (1:Ax m)) = t • Y := by
    funext i
    rw [Pi.sub_apply,← f,Pi.smul_apply]
    exact add_sub_cancel_left _ _
  have k := tension_radial g Y t
  rw [f] at k
  rw [k,e,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_left_comm] at l
  exact le_of_mul_le_mul_left l (sq_pos_of_ne_zero ht)

theorem quadratic_linear {c : C} (h : QuadraticPin c g)
    {A : C → Ax m} (b : A c=0) (w : ∀ i, A i+(A i)ᵀ=0) (u : Match g A) :
    A=0 := by
  obtain ⟨a,ha,l⟩ := h
  let Y := fun (t : ℝ) i => t⁻¹ • (exp (t • A i) - 1)
  have z : Tendsto Y (𝓝[≠] 0) (𝓝 A) := tendsto_pi_nhds.mpr fun i => exp_velocity (A i)
  have s : a * ‖A‖^2 ≤ tension g A := by
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (z.norm.pow 2))
      (((tension_cts g).tendsto A).comp z)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact quadratic_scaled l b w ht
  rw [tension_iff.mpr u] at s
  by_contra ne
  exact (mul_pos ha (pow_pos (norm_pos_iff.mpr ne) 2)).not_ge s

theorem pin_necessity {c : C} (h : QuadraticPin c g) :
    RigidLabels g ∧ TangentRigid g := by
  constructor
  · intro Q o u
    obtain ⟨a,ha,l⟩ := h
    let B := fun i => (Q c)ᵀ * Q i
    have ct : (Q c)ᵀ * Q c=1 := by
      simpa only [Orth,transpose_transpose] using (orth_transpose (o c))
    have v : Match g B := by
      intro e
      simp only [B,← Matrix.mulVec_mulVec,u e]
    have b := l B ct (fun i => orth_mul (orth_transpose (o c)) (o i))
    rw [tension_iff.mpr v] at b
    have a1 : B - (fun _ => (1:Ax m)) = 0 := by
      by_contra ne
      exact (mul_pos ha (pow_pos (norm_pos_iff.mpr ne) 2)).not_ge b
    refine ⟨Q c,o c,fun i => ?_⟩
    have et : (Q c)ᵀ * Q i=1 := congrFun (sub_eq_zero.mp a1) i
    have s := congrArg (fun X : Ax m => Q c * X) et
    simpa only [← Matrix.mul_assoc,show Q c*(Q c)ᵀ=1 from o c,one_mul,mul_one] using s
  · intro A w u i j
    let X := fun k => A k - A c
    have z (k : C) : X k+(X k)ᵀ=0 := by
      simp only [X,transpose_sub]
      rw [sub_add_sub_comm,w,w,sub_zero]
    have s : Match g X := by
      intro e
      simp only [X,Matrix.sub_mulVec,u e]
    have r := quadratic_linear h (A:=X) (by simp [X]) z s
    have eq (k : C) : A k=A c := sub_eq_zero.mp (congrFun r k)
    exact (eq i).trans (eq j).symm

theorem pin_iff (c : C) : QuadraticPin c g ↔ RigidLabels g ∧ TangentRigid g :=
  ⟨pin_necessity,fun x => anchored_quadratic c x.1 x.2⟩

end
end Relations
