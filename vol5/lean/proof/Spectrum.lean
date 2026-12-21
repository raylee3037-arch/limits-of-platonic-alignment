import LocalOptima

/-! A local training alphabet, its own whitening law and its own
positive-pair oracle. Eigenvalues may be equal at the cutoff. -/
namespace Platonic
noncomputable section
open Approx Align Finset
open scoped InnerProductSpace Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n m : ℕ}

def powerAt (B : Band E n m) (u : Fin m → E) (i : Fin n) :=
  ∑ j, ⟪B.basis i,u j⟫_ℝ^2

theorem power_range (B : Band E n m) {u : Fin m → E} (hu : Orthonormal ℝ u) (i : Fin n) :
    0 ≤ powerAt B u i ∧ powerAt B u i ≤ 1 :=
  ⟨sum_nonneg fun _ _ => sq_nonneg _,local_cap B.basis.orthonormal hu i⟩

theorem power_total (B : Band E n m) {u : Fin m → E} (hu : Orthonormal ℝ u) :
    ∑ i, powerAt B u i = m := by
  have e (j : Fin m) : ∑ i, ⟪B.basis i,u j⟫_ℝ^2 = 1 := by
    have he := B.basis.sum_inner_mul_inner (u j) (u j)
    rw [real_inner_self_eq_norm_sq,hu.norm_eq_one,one_pow] at he
    refine Eq.trans (sum_congr rfl (fun i _ => ?_)) he
    rw [sq,real_inner_comm (u j)]
  unfold powerAt
  rw [sum_comm]
  simp [e]

/-- Unselected terms at exactly the cutoff have no cost. -/
def shortfall (B : Band E n m) (u : Fin m → E) (i : Fin n) :=
  (if i ∈ univ.image B.take then B.eigen i - B.inside else 0) -
    (B.eigen i - B.inside) * powerAt B u i

theorem shortfall_nn (B : Band E n m) {u : Fin m → E} (hu : Orthonormal ℝ u) (i : Fin n) :
    0 ≤ shortfall B u i := by
  have a := power_range B hu i
  unfold shortfall
  split
  next h => exact sub_nonneg.mpr (mul_le_of_le_one_right (sub_nonneg.mpr (B.band i h).1) a.2)
  next h => exact sub_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((B.rest i h).2.trans B.gap)) a.1)

theorem shortfall_eq (B : Band E n m) (u : Fin m → E) (i : Fin n) :
    shortfall B u i = 0 ↔
      (B.inside < B.eigen i → powerAt B u i = 1) ∧
      (B.eigen i < B.inside → powerAt B u i = 0) := by
  rcases lt_trichotomy (B.eigen i) B.inside with lo|tie|hi
  · have h : i ∉ univ.image B.take := fun h => lo.not_ge (B.band i h).1
    simp [shortfall,h,lo,lo.not_gt,sub_ne_zero.mpr lo.ne]
  · simp [shortfall,tie]
  have h : i ∈ univ.image B.take := by
    by_contra h
    exact hi.not_ge ((B.rest i h).2.trans B.gap)
  have a : shortfall B u i = (B.eigen i - B.inside) * (1-powerAt B u i) := by
    simp only [shortfall,ite_eq_left h];ring
  rw [a]
  rw [mul_eq_zero,or_iff_right (sub_ne_zero.mpr hi.ne'),sub_eq_zero]
  simp [hi,hi.not_gt,eq_comm]

theorem split_excess (B : Band E n m) {u : Fin m → E} (hu : Orthonormal ℝ u) :
    excess B u = 2 * ∑ i, shortfall B u i := by
  have a : ∑ i, (if i ∈ univ.image B.take then B.eigen i - B.inside else 0) =
      (∑ i ∈ univ.image B.take, B.eigen i) - m * B.inside := by
    rw [← sum_filter]
    simp [sum_sub_distrib,card_image_of_injective _ B.take.injective]
  rw [excess,trace_expand]
  unfold shortfall
  rw [sum_sub_distrib,a]
  simp only [sub_mul,sum_sub_distrib,← mul_sum,power_total B hu]
  unfold powerAt
  ring

def TopCondition (B : Band E n m) (u : Fin m → E) : Prop :=
  ∀ i, (B.inside < B.eigen i → powerAt B u i = 1) ∧
       (B.eigen i < B.inside → powerAt B u i = 0)

theorem top_iff (B : Band E n m) {u : Fin m → E} (hu : Orthonormal ℝ u) :
    excess B u = 0 ↔ TopCondition B u := by
  rw [split_excess B hu,mul_eq_zero,or_iff_right (by norm_num : (2:ℝ) ≠ 0),
    sum_eq_zero_iff_of_nonneg (fun i _ => shortfall_nn B hu i)]
  simp only [mem_univ,true_implies,shortfall_eq,TopCondition]

variable {X : Type} [Fintype X]

/-- The band is a checked spectral certificate. On the constant direction
its eigenvalue can be put strictly below the selected centered spectrum. -/
structure Native (X : Type) [Fintype X] (m : ℕ) where
  p : X → ℝ
  pos : ∀ x, 0 < p x
  prob : ∑ x, p x = 1
  π : X → X → ℝ
  pairs : PositivePairs p π
  n : ℕ
  band : Band (Space X) n m
  action : acts p π band
  base : X → Vec m
  white : White p base
  eigen : ideal band = cols p base

def Optimal (d : Native X m) (f : X → Vec m) :=
  White d.p f ∧ ∀ g : X → Vec m, White d.p g → positiveCost d.π f ≤ positiveCost d.π g

theorem native_excess (d : Native X m) {f : X → Vec m} (h : White d.p f) :
    positiveCost d.π f - positiveCost d.π d.base =
      2 * ∑ i, shortfall d.band (cols d.p f) i := by
  rw [positive_excess d.pos d.pairs d.action d.white d.eigen h,
    split_excess _ ((white_cols d.pos).mp h).1]

theorem native_attains (d : Native X m) : Optimal d d.base := by
  refine ⟨d.white,fun g hg => sub_nonneg.mp ?_⟩
  rw [native_excess d hg]
  exact mul_nonneg (by norm_num) (sum_nonneg fun i _ =>
    shortfall_nn d.band ((white_cols d.pos).mp hg).1 i)

/-- No gap hypothesis. The objective is eliminated even in the
presence of a partially selected multiple eigenvalue. -/
theorem native_iff (d : Native X m) (f : X → Vec m) :
    Optimal d f ↔ White d.p f ∧ TopCondition d.band (cols d.p f) := by
  have a := native_attains d
  refine and_congr_right fun hf => ?_
  rw [← top_iff d.band ((white_cols d.pos).mp hf).1,
    ← positive_excess d.pos d.pairs d.action d.white d.eigen hf,sub_eq_zero]
  exact ⟨fun h => le_antisymm (h _ a.1) (a.2 _ hf), fun h g hg => h.le.trans (a.2 g hg)⟩

theorem near_iff (d : Native X m) (f : X → Vec m) (b : ℝ) :
    (White d.p f ∧ ∀ g : X → Vec m, White d.p g →
      positiveCost d.π f ≤ positiveCost d.π g + b) ↔
    White d.p f ∧ 2 * ∑ i, shortfall d.band (cols d.p f) i ≤ b := by
  refine and_congr_right fun hf => ?_
  rw [← native_excess d hf,sub_le_iff_le_add']
  exact ⟨fun h => h _ d.white, fun h g hg => h.trans (add_le_add ( (native_attains d).2 g hg) le_rfl)⟩

end
end Platonic
