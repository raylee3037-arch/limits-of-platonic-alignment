import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Univariate price of an optimal partial report. Prove uniqueness
of the interior maximizer, including a rational isolating interval. -/
namespace Suspension
open Real Set
noncomputable section

def relayP (u : ℝ) := 8 + 20*u - 3*u^2 - 34*u^3 + 17*u^4
def relayN (u : ℝ) := 2 + 2*u - 5*u^2 + 1*u^3
def relayB (u : ℝ) := -20 - 114*u - 72*u^2 + 173*u^3 + 75*u^4 - 207*u^5 + 85*u^6
def relayC (u : ℝ) := -28 + 236*u + 1269*u^2 - 48*u^3 - 2298*u^4 + 972*u^5 + 1608*u^6 - 3738*u^7 + 4401*u^8 - 2584*u^9 + 578*u^10
def relaySlope (u : ℝ) := 236 + 2538*u - 144*u^2 - 9192*u^3 + 4860*u^4 + 9648*u^5 - 26166*u^6 + 35208*u^7 - 23256*u^8 + 5780*u^9
def relayValue (u : ℝ) := (u+relayN u/√(relayP u))/(2*(1+u))

theorem relay_poly {u : ℝ} (l : 0≤u) (h : u≤1/2) :
    0<relayP u ∧ relayB u<0 ∧ 0<relaySlope u := by
  have k : 0≤1-2*u := by linarith
  have p : relayP u=(2+u-u^2)^2+4*(1+2*u-2*u^2)^2 := by unfold relayP;ring
  have g : 0<2+u-u^2 := by nlinarith
  have b : -relayB u=1+19*(1-2*u)^6 +
        342*u^1*(1-2*u)^5 +
        2352*u^2*(1-2*u)^4 +
        8003*u^3*(1-2*u)^3 +
        14295*u^4*(1-2*u)^2 +
        12903*u^5*(1-2*u)^1 +
        4661*u^6 := by
    unfold relayB
    ring
  have t : relaySlope u=1+235*(1-2*u)^9 +
        6768*u^1*(1-2*u)^8 +
        74304*u^2*(1-2*u)^7 +
        430968*u^3*(1-2*u)^6 +
        1493244*u^4*(1-2*u)^5 +
        3256488*u^5*(1-2*u)^4 +
        4505514*u^6*(1-2*u)^3 +
        3826692*u^7*(1-2*u)^2 +
        1812096*u^8*(1-2*u)^1 +
        363988*u^9 := by
    unfold relaySlope
    ring
  refine ⟨?_,?_,?_⟩
  · rw [p];positivity
  · rw [← neg_pos,b]; positivity
  rw [t];positivity

theorem relay_poly_id (u : ℝ) :
    relayB u^2-relayP u^3 = 4*(1+u)^2*relayC u := by
  unfold relayB relayP relayC
  ring

set_option maxHeartbeats 1000000 in
theorem relay_C_deriv (u : ℝ) : HasDerivAt relayC (relaySlope u) u := by
  have t := (((((((((((hasDerivAt_const u (-28:ℝ)).add (((hasDerivAt_id' u).pow 1).const_mul (236:ℝ))).add (((hasDerivAt_id' u).pow 2).const_mul (1269:ℝ))).sub (((hasDerivAt_id' u).pow 3).const_mul (48:ℝ))).sub (((hasDerivAt_id' u).pow 4).const_mul (2298:ℝ))).add (((hasDerivAt_id' u).pow 5).const_mul (972:ℝ))).add (((hasDerivAt_id' u).pow 6).const_mul (1608:ℝ))).sub (((hasDerivAt_id' u).pow 7).const_mul (3738:ℝ))).add (((hasDerivAt_id' u).pow 8).const_mul (4401:ℝ))).sub (((hasDerivAt_id' u).pow 9).const_mul (2584:ℝ))).add (((hasDerivAt_id' u).pow 10).const_mul (578:ℝ)))
  convert t using 1
  · funext w
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
    unfold relayC
    ring
  unfold relaySlope
  ring

theorem relay_P_deriv (u : ℝ) : HasDerivAt relayP (20-6*u-102*u^2+68*u^3) u := by
  have t := (((((hasDerivAt_const u (8:ℝ)).add (((hasDerivAt_id' u).pow 1).const_mul (20:ℝ))).sub (((hasDerivAt_id' u).pow 2).const_mul (3:ℝ))).sub (((hasDerivAt_id' u).pow 3).const_mul (34:ℝ))).add (((hasDerivAt_id' u).pow 4).const_mul (17:ℝ)))
  convert t using 1
  · funext w
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
    unfold relayP
    ring
  ring

theorem relay_N_deriv (u : ℝ) : HasDerivAt relayN (2-10*u+3*u^2) u := by
  have t := ((((hasDerivAt_const u (2:ℝ)).add (((hasDerivAt_id' u).pow 1).const_mul (2:ℝ))).sub (((hasDerivAt_id' u).pow 2).const_mul (5:ℝ))).add (((hasDerivAt_id' u).pow 3).const_mul (1:ℝ)))
  convert t using 1
  · funext w
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
    unfold relayN
    ring
  ring

theorem relay_rise : StrictMonoOn relayC (Icc (0:ℝ) (1/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun u _ => (relay_C_deriv u).continuousAt.continuousWithinAt
  intro u hu
  have h := interior_subset hu
  rw [(relay_C_deriv u).deriv]
  exact (relay_poly h.1 h.2).2.2

theorem relay_root :
    ∃ u ∈ Icc ((825503754:ℝ)/10^10) (825503755/10^10), relayC u=0 := by
  apply intermediate_value_Icc (by norm_num : (825503754:ℝ)/10^10≤825503755/10^10)
    (show ContinuousOn relayC _ from fun u _ => (relay_C_deriv u).continuousAt.continuousWithinAt)
  constructor <;> norm_num [relayC]

end
end Suspension
