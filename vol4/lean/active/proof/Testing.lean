import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace PhysicalID
noncomputable section
open Finset
open scoped Classical InnerProductSpace

/-! A finite transcript space, arbitrary mechanisms and an arbitrary Boolean target.
The mixtures below are over WHOLE experiments, not single observations. -/
variable {T W : Type} [Fintype T]

def mass (x : T → ℝ) : ℝ := ∑ t, |x t|

theorem mass_open (r : ℝ) : IsOpen {x : T → ℝ | mass x < r} :=
  isOpen_lt (continuous_finsetSum _ fun i _ => (continuous_apply i).abs) continuous_const

theorem mass_convex (r : ℝ) : Convex ℝ {x : T → ℝ | mass x < r} := by
  intro x hx y hy a b ha hb hab
  change mass x < r at hx
  change mass y < r at hy
  change mass (a • x + b • y) < r
  calc
    _ ≤ a * mass x + b * mass y := by
      simp only [mass, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      apply sum_le_sum
      intro i _
      simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        abs_add_le (a * x i) (b * y i)
    _ < r := by
      rcases ha.eq_or_lt with h|h
      · rw [← h, zero_add] at hab
        simpa [← h, hab] using hy
      nlinarith [mul_lt_mul_of_pos_left hx h, mul_le_mul_of_nonneg_left hy.le hb,
        congrArg (fun q : ℝ => q * r) hab]

def testPair (g : T → ℝ) : (T → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ t, x t * g t
  map_add' x y := by simp [add_mul, sum_add_distrib]
  map_smul' c x := by simp [mul_sum, mul_assoc]

theorem unit_dual (g x : T → ℝ) (hg : ∀ i, |g i| ≤ 1) :
    testPair g x ≤ mass x := by
  apply sum_le_sum
  intro i _
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hg i) (abs_nonneg (x i))])

/-- A sharp geometric test. No compactness of the parameter class. -/
theorem signed_separation (s : Set (T → ℝ)) {r : ℝ} (hr : 0 < r) :
    (∃ g : T → ℝ, (∀ t, |g t| ≤ 1) ∧ ∀ x ∈ s, r ≤ testPair g x) ↔
    ∀ x ∈ convexHull ℝ s, r ≤ mass x := by
  constructor
  · rintro ⟨g,hg,H⟩ x hx
    have sub : s ⊆ {y | r ≤ testPair g y} := fun y hy => H y hy
    have hh : r ≤ testPair g x :=
      convexHull_min sub (convex_halfSpace_ge (testPair g).isLinear r) hx
    exact hh.trans (unit_dual g x hg)
  intro H
  obtain ⟨f,u,left,right⟩ := geometric_hahn_banach_open (mass_convex (T := T) r)
    (mass_open r) (convex_convexHull ℝ s) (Set.disjoint_left.mpr (fun x hx h =>
      (H x h).not_gt hx))
  have hu : 0 < u := by
    have := left 0 (by simpa [mass] using hr)
    simpa using this
  let e (i : T) : T → ℝ := fun j => if i=j then 1 else 0
  let g (i : T) := r * f (e i) / u
  refine ⟨g, ?_, ?_⟩
  · intro i
    change |r * f (e i) / u| ≤ 1
    rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos hu, div_le_iff₀ hu, one_mul]
    by_contra! h
    have hp : 0 < |f (e i)| := pos_of_mul_pos_right (hu.trans h) hr.le
    have small : mass ((u / f (e i)) • e i) < r := by
      have hh := (div_lt_iff₀ hp).mpr h
      unfold mass
      rw [sum_eq_single i]
      · simpa [e, abs_div, abs_of_pos hu] using hh
      · intro j _ hji
        simp [e, Ne.symm hji]
      · simp
    have hi := left _ small
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (abs_pos.mp hp)] at hi
    exact lt_irrefl _ hi
  · intro x hx
    have hi := right x (subset_convexHull ℝ s hx)
    have ex : ∑ i, x i • e i = x := by
      ext j
      simp [Finset.sum_apply, e, mul_ite]
    have eq : testPair g x = r * f x / u := by
      change (∑ i, x i * g i) = _
      conv => rhs; rw [← ex, map_sum, mul_sum, sum_div]
      apply sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul]
      dsimp [g]
      ring
    rw [eq, le_div_iff₀ hu]
    exact mul_le_mul_of_nonneg_left hi hr.le

def signed (P : W → T → ℝ) (yes : W → Prop) (w : W) (t : T) : ℝ :=
  if yes w then P w t else -P w t

def risk (P : W → T → ℝ) (yes : W → Prop) (q : T → ℝ) (w : W) : ℝ :=
  ∑ t, P w t * (if yes w then 1 - q t else q t)

theorem risk_identity (P : W → T → ℝ) (yes : W → Prop) (q : T → ℝ) (w : W)
    (h : ∑ t, P w t = 1) :
    testPair (fun t => 2 * q t - 1) (signed P yes w) = 1 - 2 * risk P yes q w := by
  change (∑ t, signed P yes w t * (2 * q t - 1)) = _
  unfold risk
  rw [mul_sum, ← h, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hw : yes w <;> simp [signed, hw, h] <;> ring

/-- Exactly when there is a randomized yes/no test of worst error ≤ α. -/
theorem finite_test_iff (P : W → T → ℝ) (yes : W → Prop)
    (total : ∀ w, ∑ t, P w t = 1) {α : ℝ} (ha : α < 1 / 2) :
    (∃ q : T → ℝ, (∀ t, q t ∈ Set.Icc (0:ℝ) 1) ∧ ∀ w, risk P yes q w ≤ α) ↔
    ∀ x ∈ convexHull ℝ (Set.range (signed P yes)), 1 - 2 * α ≤ mass x := by
  rw [← signed_separation _ (by linarith : 0 < 1 - 2 * α)]
  constructor
  · rintro ⟨q,hq,h⟩
    refine ⟨fun t => 2 * q t - 1, fun i => abs_le.mpr ?_, ?_⟩
    · obtain ⟨a,b⟩ := hq i
      constructor <;> linarith
    · rintro _ ⟨w,rfl⟩
      rw [risk_identity P yes q w (total w)]
      linarith [h w]
  · rintro ⟨g,hg,h⟩
    let q (t : T) := (g t + 1)/2
    refine ⟨q, fun i => ?_, fun w => ?_⟩
    · obtain ⟨a,b⟩ := abs_le.mp (hg i)
      dsimp [q]
      constructor <;> linarith
    · have e : (fun t => 2 * q t - 1) = g := by ext t; dsimp [q]; ring
      have hi := h (signed P yes w) ⟨w,rfl⟩
      rw [← e, risk_identity P yes q w (total w)] at hi
      linarith

#print axioms mass_open
#print axioms mass_convex
#print axioms unit_dual
#print axioms signed_separation
#print axioms risk_identity
#print axioms finite_test_iff

end
end PhysicalID
