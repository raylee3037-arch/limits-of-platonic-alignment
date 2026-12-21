import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace ActiveID
noncomputable section
open Finset
open scoped Classical InnerProductSpace

variable {X : Type} [AddCommGroup X] [Module ℝ X]

def recognizes (E Q : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (U : Set X) (t : ℝ) :=
  ∀ x ∈ U, ∀ y ∈ U, Q x x = Q y y → (t ≤ E x x ↔ t ≤ E y y)

def slack (U : Set X) (x : X) := ∀ d : X, ∀ δ : ℝ, 0 < δ →
    ∃ k : ℝ, 0 < k ∧ k < δ ∧ x+k • d ∈ U ∧ x-k • d ∈ U

/-- If a single symmetric quadratic observation identifies the energy
threshold, every interior boundary vector is a generalized eigenvector. -/
theorem threshold_kernel {E Q : X →ₗ[ℝ] X →ₗ[ℝ] ℝ}
    (es : ∀ x y, E x y = E y x) (qs : ∀ x y, Q x y = Q y x)
    {U : Set X} {t : ℝ} (s : recognizes E Q U t)
    {x : X} (hx : E x x = t) (s0 : slack U x)
    (d : X) (hd : Q x d = 0) : E x d = 0 := by
  have aux (v : X) (hv : Q x v = 0) : E x v ≤ 0 := by
    by_contra! pos
    have hδ : 0 < E x v / (|E v v|+1) := by positivity
    obtain ⟨k,hk,h,l,r⟩ := s0 v _ hδ
    rw [lt_div_iff₀ (by positivity : 0 < |E v v|+1)] at h
    have b : Q (x+k • v) (x+k • v) = Q (x-k • v) (x-k • v) := by
      simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
        LinearMap.smul_apply,smul_eq_mul,qs v x,hv]
      ring
    have e := s _ l _ r b
    simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,smul_eq_mul,es v x,hx] at e
    have u : k*E v v < E x v := by nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (E v v)) hk.le]
    have w : -(E x v) < k*E v v := by nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (E v v)) hk.le]
    have h1 := e.mp (by nlinarith [mul_pos hk pos,mul_lt_mul_of_pos_left w hk])
    nlinarith [mul_pos hk pos,mul_lt_mul_of_pos_left u hk]
  have h := aux (-d) (by simp [hd])
  simpa using le_antisymm (aux _ hd) (by simpa using h)

theorem threshold_ray {E Q : X →ₗ[ℝ] X →ₗ[ℝ] ℝ}
    (es : ∀ x y, E x y = E y x) (qs : ∀ x y, Q x y = Q y x)
    {U : Set X} {t : ℝ} (ht : 0 < t) (s : recognizes E Q U t)
    {x : X} (hx : E x x = t) (s0 : slack U x) :
    Q x x ≠ 0 ∧ ∀ d, t*Q x d = Q x x*E x d := by
  have h := threshold_kernel es qs s hx s0
  constructor
  · exact fun z => ht.ne ((h x z).symm.trans hx)
  · intro d
    have e := h ((Q x x) • d-(Q x d) • x) (by simp [mul_comm])
    simp only [map_sub,map_smul,smul_eq_mul,hx] at e
    linarith

theorem pooled_identity {E Q : X →ₗ[ℝ] X →ₗ[ℝ] ℝ}
    (ρ : ℝ) (p : ρ ≠ 0) (h : ∀ x, Q x x = ρ * E x x) (U : Set X) (t : ℝ) :
    recognizes E Q U t := by
  intro x _ y _ e
  rw [h,h] at e
  rw [mul_left_cancel₀ p e]

/-- Recover the centered product from a diagonal plus independent law. -/
theorem partial_match (a b j ρ : ℝ) :
    (ρ*j+(1-ρ)*(a*b)) - a*b = ρ*(j-a*b) := by ring

/-- For a symmetric coupling, the loss of the quadratic signal is
half the expected squared difference. -/
theorem pair_loss {I : Type} [Fintype I] (p x y : I → ℝ)
    (eq : ∑ i, p i*x i^2 = ∑ i, p i*y i^2) :
    (∑ i, p i*x i^2) - (∑ i, p i*x i*y i) =
      (∑ i, p i*(x i-y i)^2)/2 := by
  have h : ∑ i, p i*(x i-y i)^2 = ∑ i, (p i*x i^2+p i*y i^2-2*(p i*x i*y i)) := by
    apply sum_congr rfl;intro _ _;ring
  rw [h,sum_sub_distrib,sum_add_distrib,← mul_sum,eq]
  ring


/-- Boundary arcs through x meet every direction in the bounded response
space. Normalization provides the nonzero coefficients a and b. -/
theorem scalar_forced {E Q : X →ₗ[ℝ] X →ₗ[ℝ] ℝ}
    (es : ∀ x y, E x y = E y x) (qs : ∀ x y, Q x y = Q y x)
    {U : Set X} {t : ℝ} (ht : 0 < t) (s : recognizes E Q U t)
    {x : X} (hx : E x x = t) (s0 : slack U x)
    (arc : ∀ v : X, ∃ a b : ℝ, b ≠ 0 ∧
      E (a • x+b • v) (a • x+b • v) = t ∧ E x (a • x+b • v) ≠ 0 ∧
      slack U (a • x+b • v)) :
    ∃ ρ : ℝ, ρ ≠ 0 ∧ ∀ v w, Q v w = ρ * E v w := by
  obtain ⟨p,h⟩ := threshold_ray es qs ht s hx s0
  refine ⟨Q x x/t,div_ne_zero p ht.ne',fun v w => ?_⟩
  obtain ⟨a,b,b0,eq,ne,ok⟩ := arc v
  let z := a • x+b • v
  have r := (threshold_ray es qs ht s eq ok).2
  have e : Q z z = Q x x := by
    apply mul_right_cancel₀ ne
    change Q z z * E x z = Q x x * E x z
    rw [← es z x,← r x,qs z x,h z,es z x]
  have H : t*Q z w = Q x x*E z w := (r w).trans (by rw [e])
  simp only [z,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at H
  rw [div_mul_eq_mul_div,eq_div_iff ht.ne']
  apply mul_left_cancel₀ b0
  linarith [congrArg (fun y : ℝ => a*y) (h w)]

#print axioms scalar_forced
#print axioms threshold_kernel
#print axioms threshold_ray
#print axioms pooled_identity
#print axioms partial_match
#print axioms pair_loss

end
end ActiveID
