import HiddenEntropy
import ApproxRows
/-! Convert the full predictive cap into a conditional bill per edge
of a two-state controller. Entropies use natural logs. -/
namespace Suspension
noncomputable section
open Finset Real
variable {R U : Type} [Fintype R] [Fintype U]

def purity (p : U → ℝ) := ∑ i, (p i)^2

theorem trace_control {μ : R → ℝ} {p : R → U → ℝ} {z : ℝ}
    (n0 : 0 < (Fintype.card U:ℝ)) (mass : ∑ r, μ r = 1)
    (rows : ∀ r, ∑ u, p r u=1) (cap : Below μ p z) :
    (Fintype.card U:ℝ)*(∑ r, μ r*purity (p r)) ≤ 1+((Fintype.card U:ℝ)-1)*z := by
  let n : ℝ := Fintype.card U
  have h (d : U) : Energy μ p (spike d) ≤ z*(n-1) := by
    have t := cap (spike d) (spike_centered d)
    rw [spike_norm,mul_left_comm z] at t
    exact le_of_mul_le_mul_left t n0
  have t : (∑ d : U, Energy μ p (spike d)) ≤ n*(z*(n-1)) := by
    refine (sum_le_sum (s:=univ) fun d _ => h d).trans ?_
    simp [n]
  rw [spike_trace μ p rows] at t
  have w : (∑ r, μ r*(n^2*(∑ d, (p r d)^2)-n)) =
      n^2*(∑ r, μ r*purity (p r))-n := by
    unfold purity
    simp_rw [mul_sub,mul_left_comm (μ _) (n^2)]
    rw [sum_sub_distrib,← mul_sum,← sum_mul,mass,one_mul]
  rw [w] at t
  change n*(∑ r, μ r*purity (p r)) ≤ 1+(n-1)*z
  apply le_of_mul_le_mul_left _ n0
  linarith

theorem two_slot_saturation {μ : R → ℝ} {p : R → Fin 6 → ℝ}
    (pos : ∀ r, 0<μ r) (mass : ∑ r, μ r = 1)
    (rows : ∀ r, ∑ u, p r u=1) (few : ∀ r, Few (p r) 2)
    (cap : Below μ p (2/5)) (r : R) : purity (p r)=1/2 := by
  have low (t : R) : 1/2 ≤ purity (p t) := by
    have h := collision_cost (rows t) (few t)
    unfold purity
    norm_num at h
    linarith
  have high := trace_control (show 0 < (Fintype.card (Fin 6):ℝ) by simp) mass rows cap
  norm_num at high
  have all : ∑ t, μ t*(purity (p t)-1/2)=0 := by
    refine le_antisymm ?_ (sum_nonneg fun i _ => mul_nonneg (pos i).le (sub_nonneg.mpr (low i)))
    simp_rw [mul_sub]
    rw [sum_sub_distrib,← sum_mul,mass]
    linarith
  have h := (sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (pos i).le (sub_nonneg.mpr (low i)))).mp all r (mem_univ _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pos r).ne')

theorem binary_saturation {x y : ℝ} (a : x+y=1) (b : x^2+y^2=1/2) :
    x=1/2 ∧ y=1/2 := by
  have t : (x-y)^2=0 := by nlinarith [congrArg (fun r : ℝ => r^2) a]
  have e := sq_eq_zero_iff.mp t
  constructor <;> linarith

theorem square_purity {x y u v : ℝ}
    (a : x+y=1/2) (b : u+v=1/2) (c : x+u=1/2) :
    x^2+y^2+u^2+v^2 = (1+((x+v)-(y+u))^2)/4 := by
  have e : y=1/2-x := by linarith
  have f : u=1/2-x := by linarith
  have g : v=x := by linarith
  rw [e,f,g]
  ring

theorem serial_price {μ v : R → ℝ} {p : R → (Fin 6 × Fin 6) → ℝ}
    (nn : ∀ r, 0≤μ r) (mass : ∑ r, μ r = 1)
    (rows : ∀ r, ∑ u, p r u=1) (cap : Below μ p (2/5))
    (lo : ∀ r, -1≤v r) (hi : ∀ r, v r≤1)
    (binary : ∀ r, purity (p r)=(1+(v r)^2)/4) :
    log 2/3 ≤ ∑ r, μ r*binEntropy ((1+v r)/2) := by
  have high := trace_control (show 0 < (Fintype.card (Fin 6 × Fin 6):ℝ) by simp) mass rows cap
  norm_num at high
  have e (r : R) : μ r*purity (p r) = (μ r+μ r*(v r)^2)/4 := by rw [binary];ring
  simp_rw [e] at high
  simp_rw [div_eq_mul_inv] at high
  rw [← sum_mul,sum_add_distrib,mass] at high
  have k : 1/3 ≤ 1-∑ r, μ r*(v r)^2 := by linarith
  have a := mul_le_mul_of_nonneg_right k (log_nonneg (show (1:ℝ)≤2 by norm_num))
  linarith [posterior_entropy μ v nn mass lo hi]

theorem chain_price {n : ℕ} (h : Fin n → ℝ) (lower : ∀ j, log 2/3 ≤ h j) :
    (1+(n:ℝ)/3)*log 2 ≤ log 2 + ∑ j, h j := by
  have low := sum_le_sum (s:=univ) fun j _ => lower j
  simp at low
  linarith

theorem markov_contraction {x y : ℝ} (a : x≤2/5) (b : y≤2/5) :
    2/3*y+2/15*x ≤ 2/5 := by linarith

theorem all_lengths (v : ℕ → ℝ) (one : v 1=2/5) (two : v 2=2/5)
    (step : ∀ n, v (n+2)=2/3*v (n+1)+2/15*v n) (n : ℕ) :
    v (n+1)≤2/5 ∧ v (n+2)≤2/5 := by
  induction n with
  | zero => exact ⟨one.le,two.le⟩
  | succ n ih =>
    exact ⟨ih.2,(step (n+1)).le.trans (markov_contraction ih.1 ih.2)⟩

end
end Suspension
