import RelayRoot
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The optimal randomized report for the fixed symmetric schedule.
The derivative sign is certified by the increasing polynomial relayC. -/
namespace Suspension
open Real Set
noncomputable section

theorem relay_diff_eq {u r : ℝ} (l : 0≤u) (hr : 0<r)
    (pr : r^2=relayP u) :
    ((1+( (2-10*u+3*u^2)*r-relayN u*((20-6*u-102*u^2+68*u^3)/(2*r)) )/r^2)*
    (2*(1+u))-(u+relayN u/r)*(2*(0+1))) / (2*(1+u))^2 =
    (r^3+relayB u)/(2*(1+u)^2*r^3) := by
  have pp : 0<1+u := by linarith
  field_simp
  unfold relayN relayB
  unfold relayP at pr
  linear_combination (4*u^3-4*u^2-20*u)*pr

theorem relay_deriv {u : ℝ} (l : 0≤u) (h : u≤1/2) :
    HasDerivAt relayValue
     (((√(relayP u))^3+relayB u)/(2*(1+u)^2*(√(relayP u))^3)) u := by
  have p := (relay_poly l h).1
  have r := sqrt_pos.mpr p
  rw [←relay_diff_eq l r (sq_sqrt p.le)]
  have v := (relay_N_deriv u).div ((relay_P_deriv u).sqrt p.ne') r.ne'
  have d := ((hasDerivAt_id' u).const_add (1:ℝ)).const_mul 2
  convert ((hasDerivAt_id' u).add v).div d (show (2:ℝ)*(1+u)≠0 by positivity) using 1
  all_goals first | rfl | simp only [Pi.add_apply,Pi.div_apply,zero_add]


theorem relay_sign {u : ℝ} (l : 0≤u) (h : u≤1/2) :
    (relayC u<0 → 0<deriv relayValue u) ∧
    (0<relayC u → deriv relayValue u<0) := by
  obtain ⟨p,b,_⟩ := relay_poly l h
  rw [(relay_deriv l h).deriv]
  let r := √(relayP u)
  have t : r^2=relayP u := sq_sqrt p.le
  have rp : 0<r := sqrt_pos.mpr p
  have pos : 0<r^3-relayB u := sub_pos.mpr (b.trans (by positivity))
  have id : (r^3+relayB u)*(r^3-relayB u)= -(4*(1+u)^2*relayC u) := by
    have e : (r^2)^3=relayP u^3 := congrArg (fun x : ℝ => x^3) t
    linarith only [relay_poly_id u,e]
  constructor
  · intro a
    apply div_pos _ (by positivity)
    apply pos_of_mul_pos_left _ pos.le
    rw [id]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) a)
  intro a
  apply div_neg_of_neg_of_pos _ (by positivity)
  apply lt_of_mul_lt_mul_right _ pos.le
  rw [id,zero_mul]
  exact neg_neg_of_pos (by positivity)


theorem relay_peaks {v : ℝ} (hv : v ∈ Icc (0:ℝ) (1/2)) (e : relayC v=0) :
    ∀ u ∈ Icc (0:ℝ) (1/2), u≠v → relayValue u<relayValue v := by
  have up : StrictMonoOn relayValue (Icc 0 v) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun u h => (relay_deriv h.1 (h.2.trans hv.2)).continuousAt.continuousWithinAt
    intro u h
    rw [interior_Icc] at h
    have hu : u∈Icc (0:ℝ) (1/2) := ⟨h.1.le,h.2.le.trans hv.2⟩
    exact (relay_sign hu.1 hu.2).1 ((relay_rise hu hv h.2).trans_eq e)
  have down : StrictAntiOn relayValue (Icc v (1/2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun u h => (relay_deriv (hv.1.trans h.1) h.2).continuousAt.continuousWithinAt
    intro u h
    rw [interior_Icc] at h
    have hu : u∈Icc (0:ℝ) (1/2) := ⟨hv.1.trans h.1.le,h.2.le⟩
    exact (relay_sign hu.1 hu.2).2 (e ▸ relay_rise hv hu h.1)
  intro u h n
  rcases n.lt_or_gt with l|l
  · exact up ⟨h.1,l.le⟩ ⟨hv.1,le_rfl⟩ l
  exact down ⟨le_rfl,hv.2⟩ ⟨l.le,h.2⟩ l

theorem unique_report :
    ∃ v ∈ Icc ((825503754:ℝ)/10^10) (825503755/10^10),
      relayC v=0 ∧ ∀ u ∈ Icc (0:ℝ) (1/2), u≠v → relayValue u<relayValue v := by
  obtain ⟨v,hv,e⟩ := relay_root
  have m : v∈Icc (0:ℝ) (1/2) :=
    ⟨le_trans (by norm_num) hv.1,hv.2.trans (by norm_num)⟩
  exact ⟨v,hv,e,relay_peaks m e⟩

end
end Suspension
