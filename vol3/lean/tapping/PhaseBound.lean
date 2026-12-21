import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Scalar version of the alignment test and a lower bound on the
variance explained by a specified subspace. All thresholds are MSEs.
Numerical premises on the experimental matrices are checked externally. -/
namespace ObservedAlignment
open Finset
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]

def Seen (K : Submodule ℝ E) (x : E) (e : ℝ) : Prop :=
  ∃ y ∈ K, ‖y‖ = 1 ∧ ‖x-y‖ ^ 2 ≤ e

def explained (K : Submodule ℝ E) (x : E) : ℝ := ‖K.starProjection x‖ ^ 2

theorem seen_iff {K : Submodule ℝ E} {x : E} {e : ℝ} (hx : ‖x‖ = 1) (he : e < 2) :
    Seen K x e ↔ (1-e/2)^2 ≤ explained K x := by
  have ht : 0 < 1-e/2 := by linarith
  unfold explained
  constructor
  · rintro ⟨y, hy, hy1, hdist⟩
    have hinner : ⟪K.starProjection x, y⟫_ℝ = ⟪x, y⟫_ℝ := by
      rw [K.inner_starProjection_left_eq_right,K.starProjection_eq_self_iff.mpr hy]
    have h := (le_abs_self _).trans (abs_real_inner_le_norm (K.starProjection x) y)
    rw [hinner,hy1,mul_one] at h
    rw [norm_sub_sq_real,hx,hy1] at hdist
    exact pow_le_pow_left₀ ht.le (by linarith) 2
  · intro h
    have hk : 1-e/2 ≤ ‖K.starProjection x‖ := by
      nlinarith [norm_nonneg (K.starProjection x)]
    have hp := ht.trans_le hk
    have hh := K.starProjection_apply_mem x
    have hin : ⟪x, K.starProjection x⟫_ℝ = ‖K.starProjection x‖ ^ 2 := by
      have hp' := K.inner_starProjection_left_eq_right x (K.starProjection x)
      rw [K.starProjection_eq_self_iff.mpr hh,real_inner_self_eq_norm_sq] at hp'
      exact hp'.symm
    let y := ‖K.starProjection x‖⁻¹ • K.starProjection x
    have hy : ‖y‖ = 1 := by
      dsimp [y]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
    refine ⟨y,K.smul_mem _ hh,hy,?_⟩
    rw [norm_sub_sq_real,hx,hy]
    have hxy : ⟪x,y⟫_ℝ = ‖K.starProjection x‖ := by
      dsimp [y]
      rw [real_inner_smul_right,hin,pow_two,← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
    rw [hxy]
    linarith

/-- Upper bound for the penalized Rayleigh quotient. The penalty
is the variance explained by any nominated subspace C. -/
def RayBound (K : ι → Submodule ℝ E) (C : Submodule ℝ E) (a : ι → ℝ) (b : ℝ) : Prop :=
  ∀ x : E, ‖x‖ = 1 → (∑ i, a i * explained (K i) x) - explained C x ≤ b

theorem unavoidable {K : ι → Submodule ℝ E} {C : Submodule ℝ E}
    {a : ι → ℝ} {b e : ℝ} {x : E} (hx : ‖x‖ = 1) (he : e < 2)
    (seen : ∀ i, Seen (K i) x e) (ha : ∀ i, 0 ≤ a i) (bound : RayBound K C a b) :
    (∑ i, a i) * (1-e/2)^2 - b ≤ explained C x := by
  have h : (∑ i, a i) * (1-e/2)^2 ≤ ∑ i, a i * explained (K i) x := by
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((seen_iff hx he).mp (seen i)) (ha i)
  linarith only [h,bound x hx]

theorem no_orthogonal_target {K : ι → Submodule ℝ E} {C : Submodule ℝ E}
    {a : ι → ℝ} {b e : ℝ} {x : E} (hx : ‖x‖ = 1) (he : e < 2)
    (ha : ∀ i, 0 ≤ a i) (bound : RayBound K C a b)
    (gap : b < (∑ i, a i) * (1-e/2)^2) (hc : C.starProjection x = 0) :
    ¬ ∀ i, Seen (K i) x e := by
  intro h
  have h1 := unavoidable hx he h ha bound
  rw [explained,hc,norm_zero] at h1
  linarith

/-- A matching upper witness makes the bound sharp to a stated margin. -/
theorem bracket {K : ι → Submodule ℝ E} {C : Submodule ℝ E}
    {a : ι → ℝ} {b e r : ℝ} {x : E}
    (he : e < 2) (ha : ∀ i, 0 ≤ a i) (bound : RayBound K C a b)
    (hx : ‖x‖ = 1) (q : ∀ i, (1-e/2)^2 ≤ explained (K i) x)
    (cap : explained C x < r) :
    (∀ y : E, ‖y‖ = 1 → (∀ i, Seen (K i) y e) →
       (∑ i, a i) * (1-e/2)^2 - b ≤ explained C y) ∧
    ∃ y : E, ‖y‖ = 1 ∧ (∀ i, Seen (K i) y e) ∧ explained C y < r := by
  exact ⟨fun _ hy seen => unavoidable hy he seen ha bound,
    x,hx,fun i => (seen_iff hx he).mpr (q i),cap⟩

theorem numeric_phase {K : ι → Submodule ℝ E} {C : Submodule ℝ E}
    {a : ι → ℝ} {x : E} (hx : ‖x‖ = 1) (seen : ∀ i, Seen (K i) x (1/10))
    (ha : ∀ i, 0 ≤ a i) (mass : ∑ i, a i = 48878/10000)
    (bound : RayBound K C a (4088831/1000000)) :
    32240/100000 < explained C x := by
  have h := unavoidable hx (by norm_num : (1:ℝ)/10 < 2) seen ha bound
  rw [mass] at h
  linarith

theorem numeric_groups {K : ι → Submodule ℝ E} {C : Submodule ℝ E}
    {a : ι → ℝ} {x : E} (hx : ‖x‖ = 1) (seen : ∀ i, Seen (K i) x (1/10))
    (ha : ∀ i, 0 ≤ a i) (mass : ∑ i, a i = 25535/10000)
    (bound : RayBound K C a (1496697/1000000)) :
    80783/100000 < explained C x := by
  have h := unavoidable hx (by norm_num : (1:ℝ)/10 < 2) seen ha bound
  rw [mass] at h
  linarith

/-- A bound on the Rayleigh quotient with the opposite sign gives
a universal upper bound on the fraction explained by C. -/
theorem unavoidable_residual {K : ι → Submodule ℝ E} {C : Submodule ℝ E}
    {a : ι → ℝ} {b e : ℝ} {x : E} (hx : ‖x‖ = 1) (he : e < 2)
    (seen : ∀ i, Seen (K i) x e) (ha : ∀ i, 0 ≤ a i)
    (bound : ∀ y : E, ‖y‖ = 1 → (∑ i, a i * explained (K i) y) + explained C y ≤ b) :
    1-b + (∑ i, a i) * (1-e/2)^2 ≤ 1 - explained C x := by
  have h : (∑ i, a i) * (1-e/2)^2 ≤ ∑ i, a i * explained (K i) x := by
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((seen_iff hx he).mp (seen i)) (ha i)
  linarith only [h,bound x hx]

theorem numeric_time_residual {K : ι → Submodule ℝ E} {C : Submodule ℝ E}
    {a : ι → ℝ} {x : E} (hx : ‖x‖ = 1) (seen : ∀ i, Seen (K i) x (1/10))
    (ha : ∀ i, 0 ≤ a i) (mass : ∑ i, a i = 102075/100000)
    (bound : ∀ y : E, ‖y‖ = 1 →
      (∑ i, a i * explained (K i) y) + explained C y ≤ 1892296/1000000) :
    2893/100000 < 1 - explained C x := by
  have h := unavoidable_residual hx (by norm_num : (1:ℝ)/10 < 2) seen ha bound
  rw [mass] at h
  linarith

theorem numeric_group_residual {K : ι → Submodule ℝ E} {C : Submodule ℝ E}
    {a : ι → ℝ} {x : E} (hx : ‖x‖ = 1) (seen : ∀ i, Seen (K i) x (1/10))
    (ha : ∀ i, 0 ≤ a i) (mass : ∑ i, a i = 21488/100000)
    (bound : ∀ y : E, ‖y‖ = 1 →
      (∑ i, a i * explained (K i) y) + explained C y ≤ 1192158/1000000) :
    177/100000 < 1 - explained C x := by
  have h := unavoidable_residual hx (by norm_num : (1:ℝ)/10 < 2) seen ha bound
  rw [mass] at h
  linarith

end
end ObservedAlignment

#print axioms ObservedAlignment.seen_iff
#print axioms ObservedAlignment.unavoidable
#print axioms ObservedAlignment.no_orthogonal_target
#print axioms ObservedAlignment.bracket
#print axioms ObservedAlignment.numeric_phase
#print axioms ObservedAlignment.numeric_groups
#print axioms ObservedAlignment.unavoidable_residual
#print axioms ObservedAlignment.numeric_time_residual
#print axioms ObservedAlignment.numeric_group_residual
