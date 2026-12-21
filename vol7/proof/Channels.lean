import Probes

/-! Conditional-expectation duality, including a preliminary physical
smoothing of the tested contrast via the upstream generative channel.
This converts the entropy extension to a criterion on the actual
positive-pair law of the exposed record. -/
namespace Suspension
noncomputable section
open Finset
variable {U R : Type} [Fintype U] [Fintype R]

def wt (a f : U → ℝ) := ∑ u, a u*f u
def quad (a f : U → ℝ) := ∑ u, a u*(f u)^2
def jointInner (a f g : U → ℝ) := ∑ u, a u*f u*g u
def send (w : R → U → ℝ) (f : U → ℝ) := fun r => ∑ u, w r u*f u

def OperatorBound (a : U → ℝ) (b : R → ℝ) (p : R → U → ℝ) (z : ℝ) :=
  ∀ f, wt a f = 0 → quad b (send p f) ≤ z*quad a f

theorem inner_cauchy (a f g : U → ℝ) (nn : ∀ u, 0≤a u) :
    jointInner a f g ^ 2 ≤ quad a f * quad a g := by
  unfold jointInner quad
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _
    exact mul_nonneg (nn i) (sq_nonneg _)
  · intro i _
    exact mul_nonneg (nn i) (sq_nonneg _)
  intro i _
  exact le_of_eq (by ring)

theorem transpose_kernel {a : U → ℝ} {b : R → ℝ} {p : R → U → ℝ} {w : U → R → ℝ}
    (adj : ∀ u r, b r*p r u = a u*w u r) (f : U → ℝ) (g : R → ℝ) :
    jointInner b (send p f) g = jointInner a (send w g) f := by
  simp only [jointInner,send,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro r _
  linear_combination f u * g r * (adj u r)

theorem mean_send {a : U → ℝ} {b : R → ℝ} {p : R → U → ℝ} {w : U → R → ℝ}
    (adj : ∀ u r, b r*p r u = a u*w u r) (row : ∀ r, ∑ u, p r u=1) (g : R → ℝ) :
    wt a (send w g) = wt b g := by
  simpa [jointInner,send,wt,row] using (transpose_kernel adj (fun _ => 1) g).symm

theorem transfer {a : U → ℝ} {b : R → ℝ} {p : R → U → ℝ} {w : U → R → ℝ} {z : ℝ}
    (na : ∀ u, 0≤a u) (nb : ∀ r, 0≤b r) (nz : 0≤z)
    (adj : ∀ u r, b r*p r u = a u*w u r) (row : ∀ r, ∑ u, p r u=1)
    (cap : OperatorBound a b p z) : OperatorBound b a w z := by
  intro g h
  let f := send w g
  have t : wt a f=0 := (mean_send adj row g).trans h
  have v := cap f t
  have k := inner_cauchy b (send p f) g nb
  rw [transpose_kernel adj f g] at k
  have m : jointInner a (send w g) f = quad a f := by
    simp only [jointInner,quad,sq,← mul_assoc,f]
  rw [m] at k
  have g0 : 0≤quad b g := sum_nonneg fun i _ => mul_nonneg (nb i) (sq_nonneg _)
  have f0 : 0≤quad a f := sum_nonneg fun i _ => mul_nonneg (na i) (sq_nonneg _)
  change quad a f ≤ z*quad b g
  rcases f0.eq_or_lt with e|e
  · rw [← e]
    exact mul_nonneg nz g0
  apply le_of_mul_le_mul_left _ e
  linarith [mul_le_mul_of_nonneg_right v g0]

theorem transfer_iff {a : U → ℝ} {b : R → ℝ} {p : R → U → ℝ} {w : U → R → ℝ} {z : ℝ}
    (na : ∀ u, 0≤a u) (nb : ∀ r, 0≤b r) (nz : 0≤z)
    (adj : ∀ u r, b r*p r u = a u*w u r) (row : ∀ r, ∑ u, p r u=1)
    (rev : ∀ u, ∑ r, w u r=1) :
    OperatorBound a b p z ↔ OperatorBound b a w z :=
  ⟨transfer na nb nz adj row,transfer nb na nz (fun r u => (adj u r).symm) rev⟩

def tableScore (J : R → R → ℝ) (g : R → ℝ) := ∑ r, ∑ t, J r t * g r * g t
def twoCopies (a : U → ℝ) (w : U → R → ℝ) :=
  fun r t => ∑ u, a u * w u r * w u t

theorem two_copy_score (a : U → ℝ) (w : U → R → ℝ) (g : R → ℝ) :
    tableScore (twoCopies a w) g = quad a (send w g) := by
  unfold tableScore twoCopies quad send
  simp only [sq,sum_mul,mul_sum]
  rw [show (∑ r, ∑ t, ∑ u, a u*w u r*w u t*g r*g t) =
      ∑ u, ∑ r, ∑ t, a u*w u r*w u t*g r*g t by
      rw [sum_comm (f:=fun u r => ∑ t, a u*w u r*w u t*g r*g t)]
      apply sum_congr rfl; intro r _; rw [sum_comm]]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro t _
  ring

theorem probe_score_iff {a : U → ℝ} {b : R → ℝ} {p : R → U → ℝ} {w : U → R → ℝ} {z : ℝ}
    (na : ∀ u, 0≤a u) (nb : ∀ r, 0≤b r) (nz : 0≤z)
    (adj : ∀ u r, b r*p r u = a u*w u r) (row : ∀ r, ∑ u, p r u=1)
    (rev : ∀ u, ∑ r, w u r=1) :
    (∀ f, wt a f=0 → -(deriv (deriv (tap b (send p f))) 0) ≤ z*quad a f) ↔
    (∀ g, wt b g=0 → tableScore (twoCopies a w) g ≤ z*quad b g) := by
  simp only [two_copy_score,(entropy_curvature _ _).deriv,neg_neg]
  exact transfer_iff na nb nz adj row rev

def renew (a : U → ℝ) (b : R → ℝ) (w : U → R → ℝ) (s : ℝ) :=
  fun r t => s * twoCopies a w r t + (1-s)*b r*b t

theorem renew_score (a : U → ℝ) (b : R → ℝ) (w : U → R → ℝ) (s : ℝ)
    (g : R → ℝ) (mean : wt b g = 0) :
    tableScore (renew a b w s) g = s*quad a (send w g) := by
  rw [← two_copy_score]
  have e : tableScore (renew a b w s) g =
      s * tableScore (twoCopies a w) g + (1-s)*wt b g*wt b g := by
    unfold tableScore renew wt
    simp only [sum_mul,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro t _
    ring
  rw [e,mean,mul_zero,add_zero]

theorem uniform_bound {b : R → ℝ} {p : R → U → ℝ} {z : ℝ}
    (hu : 0 < (Fintype.card U:ℝ)) :
    OperatorBound (fun _ : U => (Fintype.card U:ℝ)⁻¹) b p z ↔ Below b p z := by
  have nz := hu.ne'
  simp only [OperatorBound,wt,quad,← mul_sum,Below,Energy,send]
  simp only [inv_mul_eq_div,div_eq_zero_iff,nz,
    or_false]
  apply forall_congr'
  intro f
  apply imp_congr_right
  intro _
  rw [← mul_div_assoc,le_div_iff₀ hu,mul_comm]

end
end Suspension
