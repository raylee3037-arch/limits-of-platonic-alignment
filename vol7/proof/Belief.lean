import Prices
import Routes
import Mathlib.Tactic.FieldSimp
/-! Public conditional beliefs. A split of the observed symbol is
implemented by a single local random kernel. The lifted update leaves the
law inside each observable fibre intact. -/
namespace Suspension
noncomputable section
open Finset
variable {X R D A : Type} [Fintype X] [Fintype R]

def PosteriorPlan (p : X → ℝ) (w : R → ℝ) (q : R → X → ℝ) :=
  ∀ x, ∑ r, w r*q r x=p x

def dispatch (p : X → ℝ) (w : R → ℝ) (q : R → X → ℝ) :=
  fun x r => w r*q r x/p x

omit [Fintype X] in
theorem dispatch_normalized {p : X → ℝ} {w : R → ℝ} {q : R → X → ℝ}
    (ep : ∀ x, 0<p x) (s : PosteriorPlan p w q) (x : X) :
    ∑ r, dispatch p w q x r=1 := by
  unfold dispatch
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,s x,mul_inv_cancel₀ (ep _).ne']

omit [Fintype X] [Fintype R] in
theorem dispatch_mass {p : X → ℝ} {w : R → ℝ} {q : R → X → ℝ}
    (ep : ∀ x, 0<p x) (x : X) (r : R) :
    p x*dispatch p w q x r=w r*q r x := by
  exact mul_div_cancel₀ _ (ep x).ne'

omit [Fintype X] in
theorem admissible_split {p : X → ℝ} {w : R → ℝ} {q : R → X → ℝ}
    (ep : ∀ x, 0<p x) (iw : ∀ r, 0≤w r) (iq : ∀ r x, 0≤q r x) :
    PosteriorPlan p w q ↔
    ∃ k : X → R → ℝ, (∀ x r, 0≤k x r) ∧ (∀ x, ∑ r, k x r=1) ∧
      ∀ x r, p x*k x r=w r*q r x := by
  constructor
  · intro s
    exact ⟨dispatch p w q,fun i j => div_nonneg (mul_nonneg (iw j) (iq j i)) (ep i).le,
      dispatch_normalized ep s,dispatch_mass ep⟩
  · rintro ⟨k,_,row,bayes⟩ x
    simp_rw [← bayes x]
    rw [← mul_sum,row,mul_one]

omit [Fintype R] [Fintype X] in
theorem local_update (p : X → ℝ) (w : R → ℝ) (q : R → X → ℝ)
    (obs : D → X) (prior : D → ℝ) (act : R → X → A → ℝ) (d : D) (a : A) (r : R) :
    prior d*dispatch p w q (obs d) r * act r (obs d) a =
      w r*(prior d / p (obs d) * q r (obs d) * act r (obs d) a) := by
  unfold dispatch
  ring

theorem convex_posteriors {p : X → ℝ} {w : R → ℝ} {q : R → X → ℝ}
    (s : PosteriorPlan p w q) (f : X → ℝ) :
    ∑ r, w r*(∑ x, q r x*f x)=∑ x, p x*f x := by
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,s _]

theorem bellman_lower {p : X → ℝ} {w : R → ℝ} {q : R → X → ℝ}
    (s : PosteriorPlan p w q) (nn : ∀ r, 0≤w r)
    (f : X → ℝ) (continuation : R → ℝ)
    (price : ∀ r, ∑ x, q r x*f x ≤ continuation r) :
    (∑ x, p x*f x) ≤ ∑ r, w r*continuation r := by
  rw [← convex_posteriors s f]
  exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (price r) (nn r)

/-- For a list of posterior directions, any nonnegative combination
gives an impossibility or price certificate without choosing a policy
after the direction is known. -/
theorem design_dual (c t lower : ℝ) (w v : R → ℝ) (nn : ∀ r, 0≤w r)
    (certificate : lower ≤ c+∑ r, w r*(v r-t)) (ok : ∀ r, v r≤t) :
    lower ≤ c := by
  have h := sum_nonpos (s:=univ) fun r _ =>
    mul_nonpos_of_nonneg_of_nonpos (nn r) (sub_nonpos.mpr (ok r))
  exact certificate.trans (add_le_of_nonpos_right h)

end
end Suspension
