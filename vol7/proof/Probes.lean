import Exposure
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Curvature of an ordinary binary reading at zero contrast. Units here
are nats. The article converts bits to nats by multiplying by log 2. -/
namespace Suspension
noncomputable section
open Real Filter Finset
open scoped Topology
variable {R U : Type} [Fintype R] [Fintype U]

def chance (a t : ℝ) := 1/2 + t*(a/2)
def slopeTap (a t : ℝ) := (log (1-chance a t)-log (chance a t))*(a/2)
def tap (μ a : R → ℝ) (t : ℝ) := ∑ r, μ r * Real.binEntropy (chance (a r) t)
def slopeCost (μ a : R → ℝ) (t : ℝ) := ∑ r, μ r * slopeTap (a r) t

theorem chance_deriv (a t : ℝ) : HasDerivAt (chance a) (a/2) t := by
  convert (((hasDerivAt_id' t).mul_const (a/2)).const_add (1/2 : ℝ)) using 1
  · rfl
  ring

theorem probe_deriv (a t : ℝ) (lo : chance a t ≠ 0) (hi : chance a t ≠ 1) :
    HasDerivAt (fun z => Real.binEntropy (chance a z)) (slopeTap a t) t :=
  (Real.hasDerivAt_binEntropy lo hi).comp t (chance_deriv a t)

theorem slope_deriv (a : ℝ) : HasDerivAt (slopeTap a) (-(a^2)) 0 := by
  have h := chance_deriv a 0
  have r := ((((h.const_sub 1).log (by norm_num [chance])).sub
    (h.log (by norm_num [chance]))).mul_const (a/2))
  convert r using 1
  · rfl
  norm_num [chance]
  ring

theorem tap_slope (μ a : R → ℝ) :
    deriv (tap μ a) =ᶠ[𝓝 0] slopeCost μ a := by
  have local' : ∀ᶠ t in 𝓝 (0:ℝ), ∀ r, chance (a r) t ≠ 0 ∧ chance (a r) t ≠ 1 := by
    rw [eventually_all]
    intro r
    have c := (chance_deriv (a r) 0).continuousAt
    exact (c.eventually_ne (by norm_num [chance])).and (c.eventually_ne (by norm_num [chance]))
  filter_upwards [local'] with t ht
  unfold tap slopeCost
  exact (HasDerivAt.fun_sum (u:=univ) fun r _ =>
    (probe_deriv (a r) t (ht r).1 (ht r).2).const_mul (μ r)).deriv

theorem entropy_curvature (μ a : R → ℝ) :
    HasDerivAt (deriv (tap μ a)) (-(∑ r, μ r*(a r)^2)) 0 := by
  have h : HasDerivAt (slopeCost μ a) (∑ r, μ r * -((a r)^2)) 0 :=
    HasDerivAt.fun_sum (u:=univ) fun r _ => (slope_deriv (a r)).const_mul (μ r)
  simp only [mul_neg,sum_neg_distrib] at h
  exact h.congr_of_eventuallyEq (tap_slope μ a)

theorem probe_energy (μ : R → ℝ) (p : R → U → ℝ) (f : U → ℝ) :
    -(deriv (deriv (tap μ (fun r => ∑ u, p r u * f u))) 0) = Energy μ p f := by
  rw [(entropy_curvature _ _).deriv,neg_neg]
  rfl

theorem curvature_iff (μ : R → ℝ) (p : R → U → ℝ) (z : ℝ) :
    Below μ p z ↔ ∀ f : U → ℝ, (∑ u, f u)=0 →
      (Fintype.card U:ℝ) * -(deriv (deriv (tap μ (fun r => ∑ u, p r u * f u))) 0)
          ≤ z * ∑ u, f u^2 := by
  simp only [probe_energy,Below]

end
end Suspension
