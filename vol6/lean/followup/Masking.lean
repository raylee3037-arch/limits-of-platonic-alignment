import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Scalar steps of the Gaussian overlap argument, a two-hidden-layer ReLU
construction, and the transfer of sharp asymptotic prices to a criterion
for diminishing probabilities. The integration, SVD and passage from the
Gaussian model to the uniform price assumptions are in the companion text. -/
namespace Stable
noncomputable section
open Filter

def posPart (x : ℝ) := max x 0

def routed (k u v : ℝ) :=
  let width := posPart (v-k*u) + posPart (k*u-v)
  posPart ((posPart u-posPart (-u))-width) -
    posPart ((posPart (-u)-posPart u)-width)

theorem relu_diff (u : ℝ) : posPart u - posPart (-u) = u := by
  unfold posPart
  rcases le_total u 0 with h|h
  · rw [max_eq_right h,max_eq_left (by linarith)]
    ring
  · rw [max_eq_left h,max_eq_right (by linarith)]
    ring

theorem relu_abs (u : ℝ) : posPart u + posPart (-u) = |u| := by
  unfold posPart
  rcases le_total u 0 with h|h
  · rw [max_eq_right h,max_eq_left (by linarith),abs_of_nonpos h,zero_add]
  · rw [max_eq_left h,max_eq_right (by linarith),abs_of_nonneg h,add_zero]

theorem route_formula (k u v : ℝ) :
    routed k u v = posPart (u-|v-k*u|) - posPart (-u-|v-k*u|) := by
  unfold routed
  rw [show k*u-v = -(v-k*u) by ring,relu_abs]
  have g : posPart (-u)-posPart u = -u := by linarith [relu_diff u]
  rw [g,relu_diff]

theorem route_on (k u : ℝ) : routed k u (k*u) = u := by
  rw [route_formula,sub_self,abs_zero,sub_zero,sub_zero,relu_diff]

theorem route_off {k l : ℝ} (h : 1 ≤ |l-k|) (u : ℝ) :
    routed k u (l*u) = 0 := by
  rw [route_formula,← sub_mul,abs_mul]
  have a : |u| ≤ |l-k| * |u| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h (abs_nonneg u)
  have b : u-|l-k| * |u| ≤ 0 := sub_nonpos.mpr ((le_abs_self u).trans a)
  have c : -u-|l-k| * |u| ≤ 0 := sub_nonpos.mpr ((neg_le_abs u).trans a)
  unfold posPart
  rw [max_eq_right b,max_eq_right c,sub_self]

theorem finite_router {I J : Type} [Fintype I] [Fintype J] (k : I → ℝ)
    (sep : ∀ i j, i ≠ j → 1 ≤ |k i-k j|) (w : I → J → ℝ) (u : J → ℝ) (i : I) :
    (∑ a, ∑ j, w a j * routed (k a) (u j) (k i * u j)) = ∑ j, w i j * u j := by
  rw [Finset.sum_eq_single i]
  · simp only [route_on]
  · intro a _ ne
    exact Finset.sum_eq_zero fun j _ => by rw [route_off (sep i a ne.symm),mul_zero]
  · simp

theorem density_floor {d dmax s a b : ℝ} {m : ℕ}
    (pd : 0 < d) (bound : d ≤ dmax) (ps : 0 < s) (energy : a ≤ b) :
    s^m / dmax * (Real.exp (-b) / s^m) ≤ Real.exp (-a) / d := by
  have t : 0 < dmax := pd.trans_le bound
  have eq : s^m / dmax * (Real.exp (-b) / s^m) = Real.exp (-b) / dmax := by
    field_simp
  rw [eq]
  exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) pd bound

theorem var4 (p a b c d : ℝ) :
    ((p-a)^2+(p-b)^2+(p-c)^2+(p-d)^2)/4 =
    (p-(a+b+c+d)/4)^2 +
    ((a-b)^2+(a-c)^2+(a-d)^2+(b-c)^2+(b-d)^2+(c-d)^2)/16 := by ring

theorem overlap_floor {u v w z r : ℝ} (ru : r ≤ u) (rv : r ≤ v)
    (rw' : r ≤ w) (rz : r ≤ z) (nn : 0 ≤ r) (p a b c d : ℝ) :
    r*((a-b)^2+(a-c)^2+(a-d)^2+(b-c)^2+(b-d)^2+(c-d)^2)/16 ≤
    (u*(p-a)^2+v*(p-b)^2+w*(p-c)^2+z*(p-d)^2)/4 := by
  have h := var4 p a b c d
  have t := congrArg (fun x => r*x) h
  linarith only [t,mul_nonneg nn (sq_nonneg (p-(a+b+c+d)/4)),
    mul_le_mul_of_nonneg_right ru (sq_nonneg (p-a)),
    mul_le_mul_of_nonneg_right rv (sq_nonneg (p-b)),
    mul_le_mul_of_nonneg_right rw' (sq_nonneg (p-c)),
    mul_le_mul_of_nonneg_right rz (sq_nonneg (p-d))]

theorem weighted_improvement {u v w z g : ℝ} (pg : 0 < g)
    (amgm : 4*g ≤ u+v+w+z) (p a b c d : ℝ) :
    (u*a^2+v*b^2+w*c^2+z*d^2)/4 -
      (u*a+v*b+w*c+z*d)^2/(16*g) ≤
    (u*(p-a)^2+v*(p-b)^2+w*(p-c)^2+z*(p-d)^2)/4 := by
  let y := u*a+v*b+w*c+z*d
  have t : 0 < 16*g := by linarith
  have hp := mul_le_mul_of_nonneg_right amgm (sq_nonneg p)
  have lower : 0 ≤ g*p^2 - p*y/2 + y^2/(16*g) := by
    rw [← neg_le_iff_add_nonneg',le_div_iff₀ t]
    linarith only [sq_nonneg (4*g*p-y)]
  dsimp [y] at lower
  linarith only [hp,lower]

theorem mask_risk {p a b I inc S : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1)
    (full : I ≤ a) (hidden : I+inc ≤ b) :
    S+I+p*inc ≤ S+(1-p)*a+p*b := by
  linarith [mul_le_mul_of_nonneg_left full (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left hidden lo]

theorem price_each {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) :
    1-x ≤ 1-x^4 ∧ 1-x^4 ≤ 4*(1-x) := by
  have b := mul_nonneg lo (sub_nonneg.mpr hi)
  have c := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hi)
  have d := mul_nonneg (pow_nonneg lo 3) (sub_nonneg.mpr hi)
  constructor
  · linarith
  · nlinarith [sq_nonneg (x^2-1),sq_nonneg (x-1)]

theorem price_bounds {I : Type} [Fintype I] (x : I → ℝ)
    (lo : ∀ i, 0 ≤ x i) (hi : ∀ i, x i ≤ 1) :
    (∑ i, (1-x i)) ≤ ∑ i, (1-(x i)^4) ∧
    (∑ i, (1-(x i)^4)) ≤ 4 * ∑ i, (1-x i) := by
  constructor
  · exact Finset.sum_le_sum fun i _ => (price_each (lo i) (hi i)).1
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (price_each (lo i) (hi i)).2

/-- The lower price approximates at least half the alignment error uniformly
as the allowed excess shrinks. For arbitrarily small positive prices one can
approximate a nonzero distance. Both conditions concern the original risks. -/
theorem mask_ratio_iff {X : Type} (p η : ℕ → ℝ) (h : ℕ → X → ℝ) (D B : X → ℝ)
    (pp : ∀ n, 0 ≤ p n) (ep : ∀ n, 0 < η n)
    (lower : ∀ n x, p n * B x ≤ h n x)
    (transfer : ∀ t : ℝ, 0 < t → ∀ᶠ n in atTop,
      ∀ x, h n x ≤ η n → D x ≤ 2*B x + t)
    (lift : ∀ c : ℝ, 0 < c → ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop,
      ∀ s : ℝ, 0 < s → ∃ x, d ≤ D x ∧ h n x < c*p n+s) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, h n x ≤ η n → D x < ε) ↔
    (∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, η n < c*p n) := by
  constructor
  · intro st c hc
    obtain ⟨d,pd,w⟩ := lift (c/2) (half_pos hc)
    filter_upwards [st d pd,w] with n good hit
    by_contra! q
    have r : 0 < η n - c/2*p n := by linarith [ep n]
    obtain ⟨x,bad,ok⟩ := hit _ r
    exact (good x (by linarith)).not_ge bad
  · intro cheap ε he
    filter_upwards [transfer _ (half_pos he),cheap (ε/4) (by linarith)] with n small b
    intro x ok
    have v : p n * B x < p n * (ε/4) := by rw [mul_comm (p n) (ε/4)]; exact (lower n x).trans_lt (ok.trans_lt b)
    have z := lt_of_mul_lt_mul_left v (pp n)
    linarith [small x ok]

end
end Stable
