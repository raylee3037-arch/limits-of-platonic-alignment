import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Simultaneous polar readouts of arbitrary output dimension.
The separating functional knows the observation maps and the proposed frames,
but no readout coefficients. No regularity of a linear image is presumed. -/
namespace StableViews
open scoped InnerProductSpace
noncomputable section

section Linear
variable {A Y Z : Type} [AddCommGroup A] [Module ℝ A]
  [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]

theorem factor_on_range (T : A →ₗ[ℝ] Y) (f : A →ₗ[ℝ] Z)
    (h : ∀ a, T a = 0 → f a = 0) :
    ∃ g : Y →ₗ[ℝ] Z, ∀ a, g (T a) = f a := by
  obtain ⟨i,hi⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨g,hg⟩ := (f.comp i).exists_extend
  refine ⟨g,fun a => ?_⟩
  let b := T.rangeRestrict a
  have eb : T (i b) = T a := by
    exact congrArg Subtype.val (DFunLike.congr_fun hi b)
  have hf := h (i b - a) (by rw [map_sub,eb,sub_self])
  rw [map_sub,sub_eq_zero] at hf
  exact (show g (T a) = f (i b) from DFunLike.congr_fun hg b).trans hf

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

theorem cone_alternative (X : A →ₗ[ℝ] Y) (J : S →ₗ[ℝ] Y) (C : Set S)
    (hc : Convex ℝ C) (ho : IsOpen C) :
    (∃ (a : A) (r : S), r ∈ C ∧ X a = J r) ↔
    ¬ ∃ g : Y →ₗ[ℝ] ℝ, (∀ a, g (X a) = 0) ∧ ∀ r ∈ C, 0 < g (J r) := by
  classical
  constructor
  · rintro ⟨a,r,hr,eq⟩ ⟨g,hg,hpos⟩
    have e := hpos r hr
    rw [← eq,hg] at e
    exact lt_irrefl _ e
  intro hn
  by_contra h
  let L := X.range.comap J
  have hd : Disjoint C (L : Set S) := by
    apply Set.disjoint_left.mpr
    intro r hr hm
    obtain ⟨a,ha⟩ := LinearMap.mem_range.mp (show J r ∈ X.range from hm)
    exact h ⟨a,r,hr,ha⟩
  obtain ⟨f,b,hf,hb⟩ := geometric_hahn_banach_open hc ho L.convex hd
  have h0 := hb 0 L.zero_mem
  rw [map_zero] at h0
  have hz : ∀ r ∈ L, f r = 0 := by
    intro r hr
    by_contra ne
    have hh := hb _ (L.smul_mem ((b-1) / f r) hr)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ ne] at hh
    linarith
  let G := (-f.toLinearMap).comp (LinearMap.snd ℝ A S)
  have he : ∀ x : A × S, (X.coprod J) x = 0 → G x = 0 := by
    rintro ⟨a,r⟩ ha
    change X a + J r = 0 at ha
    have hr : r ∈ L := by
      change J r ∈ X.range
      refine ⟨-a,?_⟩
      rw [map_neg,eq_neg_of_add_eq_zero_left ha,neg_neg]
    change -f r = 0
    rw [hz r hr,neg_zero]
  obtain ⟨g,hg⟩ := factor_on_range _ _ he
  apply hn
  refine ⟨g,fun a => ?_,fun r hr => ?_⟩
  · have eq := hg (a,0)
    change g (X a + J 0) = -f 0 at eq
    simpa using eq
  · have eq := hg (0,r)
    change g (X 0 + J r) = -f r at eq
    rw [map_zero,zero_add] at eq
    rw [eq]
    exact neg_pos.mpr ((hf r hr).trans_le h0)
end Linear

section Polar
variable {U F ι : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Real symmetric endomorphisms. Symmetry is built into the ambient space
in which strict positivity is open. -/
def symSpace (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] :
    Submodule ℝ (U →L[ℝ] U) where
  carrier := {r | ∀ x y : U, ⟪r x,y⟫_ℝ = ⟪x,r y⟫_ℝ}
  zero_mem' := by intro x y; simp
  add_mem' := by
    intro a b ha hb x y
    change ⟪a x + b x,y⟫_ℝ = ⟪x,a y + b y⟫_ℝ
    rw [inner_add_left,inner_add_right,ha x y,hb x y]
  smul_mem' := by
    intro c a ha x y
    change ⟪c • a x,y⟫_ℝ = ⟪x,c • a y⟫_ℝ
    rw [real_inner_smul_left,real_inner_smul_right,ha x y]

/-- A product of positive definite cones with a joint, unspecified lower bound.
For finitely many finite-dimensional factors it is exactly strict positivity. -/
def positiveFactors (ι U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] :
    Set (ι → symSpace U) :=
  {R | ∃ γ : ℝ, 0 < γ ∧ ∀ e x, γ * ‖x‖ ^ 2 ≤ ⟪(R e).val x,x⟫_ℝ}

theorem positive_convex : Convex ℝ (positiveFactors ι U) := by
  apply convex_iff_forall_pos.mpr
  rintro A ⟨s,hs,ha⟩ B ⟨t,ht,hb⟩ a b h₁ h₂ _
  refine ⟨a*s + b*t,add_pos (mul_pos h₁ hs) (mul_pos h₂ ht),fun e x => ?_⟩
  change _ ≤ ⟪a • (A e).val x + b • (B e).val x,x⟫_ℝ
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,add_mul,mul_assoc,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (ha e x) h₁.le)
    (mul_le_mul_of_nonneg_left (hb e x) h₂.le)

theorem positive_open [Fintype ι] : IsOpen (positiveFactors ι U) := by
  apply Metric.isOpen_iff.mpr
  rintro A ⟨s,hs,ha⟩
  refine ⟨s/2,half_pos hs,?_⟩
  intro B hb
  have h : ‖A-B‖ < s/2 := by
    have h' := Metric.mem_ball.mp hb
    rw [dist_comm,dist_eq_norm] at h'
    exact h'
  refine ⟨s/2,half_pos hs,fun e x => ?_⟩
  let T := ((A-B) e).val
  have ht : ‖T‖ ≤ s/2 := (norm_le_pi_norm (A-B) e).trans h.le
  have step : ⟪T x,x⟫_ℝ ≤ s/2 * ‖x‖^2 := calc
    _ ≤ ‖T x‖ * ‖x‖ := real_inner_le_norm _ _
    _ ≤ s/2 * ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_right
      ((T.le_opNorm x).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring
  change ⟪(A e).val x - (B e).val x,x⟫_ℝ ≤ _ at step
  rw [inner_sub_left] at step
  linarith [ha e x]

abbrev Frames (ι U F : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] := ι → U →L[ℝ] F

def composeFactors (V : Frames ι U F) : (ι → symSpace U) →ₗ[ℝ] Frames ι U F where
  toFun R e := (V e).comp (R e).val
  map_add' A B := by
    funext e
    apply ContinuousLinearMap.ext
    intro x
    change V e ((A e).val x + (B e).val x) = _
    exact map_add _ _ _
  map_smul' a A := by
    funext e
    apply ContinuousLinearMap.ext
    intro x
    change V e (a • (A e).val x) = _
    exact map_smul _ _ _

def white (V : Frames ι U F) : Prop := ∀ e x, ‖V e x‖ = ‖x‖

variable {A : Type} [AddCommGroup A] [Module ℝ A]

def realizes (X : A →ₗ[ℝ] Frames ι U F) (V : Frames ι U F) (a : A) : Prop :=
  ∃ R ∈ positiveFactors ι U, X a = composeFactors V R

def compatible (X : A →ₗ[ℝ] Frames ι U F) (V : Frames ι U F) : Prop :=
  ¬ ∃ g : Frames ι U F →ₗ[ℝ] ℝ, (∀ a, g (X a) = 0) ∧
    ∀ r ∈ positiveFactors ι U, 0 < g (composeFactors V r)

theorem polar_criterion [Fintype ι] (X : A →ₗ[ℝ] Frames ι U F) (V : Frames ι U F) :
    (∃ a, realizes X V a) ↔ compatible X V :=
  cone_alternative X (composeFactors V) _ positive_convex positive_open

def within (V W : Frames ι U F) (ε : ℝ) : Prop :=
  ∀ e x, ‖x‖ = 1 → ‖V e x - W e x‖ ^ 2 ≤ ε

theorem frame_budget (V W : Frames ι U F) (hv : white V) (hw : white W) (ε : ℝ) :
    within V W ε ↔ ∀ e x, ‖x‖ = 1 → 1 - ε / 2 ≤ ⟪V e x,W e x⟫_ℝ := by
  unfold within
  apply forall_congr'
  intro e
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  rw [norm_sub_sq_real,hv e x,hw e x,hx]
  constructor <;> intro q <;> linarith

variable {I : Type} [Fintype ι]

theorem shared_frames_iff (X : I → A →ₗ[ℝ] Frames ι U F)
    (allowed : Frames ι U F → Prop) (ε : ℝ) :
    (∃ (a : I → A) (H : Frames ι U F) (V : I → Frames ι U F),
      white H ∧ allowed H ∧ ∀ i, white (V i) ∧ realizes (X i) (V i) (a i) ∧ within (V i) H ε) ↔
    (∃ (H : Frames ι U F) (V : I → Frames ι U F), white H ∧ allowed H ∧
      ∀ i, white (V i) ∧ compatible (X i) (V i) ∧
        ∀ e x, ‖x‖ = 1 → 1 - ε / 2 ≤ ⟪V i e x,H e x⟫_ℝ) := by
  classical
  constructor
  · rintro ⟨a,H,V,hh,hH,h⟩
    refine ⟨H,V,hh,hH,fun i => ?_⟩
    obtain ⟨hw,he,hb⟩ := h i
    exact ⟨hw,(polar_criterion _ _).mp ⟨a i,he⟩,(frame_budget _ _ hw hh ε).mp hb⟩
  rintro ⟨H,V,hh,hH,h⟩
  have ha : ∀ i, ∃ a, realizes (X i) (V i) a :=
    fun i => (polar_criterion _ _).mpr (h i).2.1
  refine ⟨fun i => (ha i).choose,H,V,hh,hH,fun i => ?_⟩
  exact ⟨(h i).1,(ha i).choose_spec,(frame_budget _ _ (h i).1 hh ε).mpr (h i).2.2⟩
end Polar

theorem compact_uniform_iff {T J : Type} [TopologicalSpace T] {K : Set T}
    (hK : IsCompact K) (ok : J → Set T) (h : ∀ e, IsClosed (ok e)) :
    (∃ a ∈ K, ∀ e, a ∈ ok e) ↔ ∀ t : Finset J, ∃ a ∈ K, ∀ e ∈ t, a ∈ ok e := by
  constructor
  · rintro ⟨a,ha,hall⟩ t
    exact ⟨a,ha,fun e _ => hall e⟩
  intro hf
  have hfin : ∀ t : Finset J, (K ∩ ⋂ e ∈ t, ok e).Nonempty := by
    intro t
    obtain ⟨a,ha,hok⟩ := hf t
    exact ⟨a,ha,Set.mem_iInter.mpr fun e => Set.mem_iInter.mpr (hok e)⟩
  obtain ⟨a,ha,hall⟩ := hK.inter_iInter_nonempty ok h hfin
  exact ⟨a,ha,Set.mem_iInter.mp hall⟩

end
end StableViews

#print axioms StableViews.factor_on_range
#print axioms StableViews.cone_alternative
#print axioms StableViews.positive_convex
#print axioms StableViews.positive_open
#print axioms StableViews.polar_criterion
#print axioms StableViews.frame_budget
#print axioms StableViews.shared_frames_iff
#print axioms StableViews.compact_uniform_iff
