import EndToEnd
/-! End-to-end lower bound for arbitrary randomized physical channel
and any refinement of its current public symbol. One private state would
publish the required low digit to a population predictor. -/
namespace Suspension
noncomputable section
open Finset Align
open scoped Classical
variable {A B R D Y : Type} [Fintype A] [Fintype B] [Fintype R]

def AnyFit (b : R → ℝ) (w : Digit → R → ℝ) :=
  FitsLoss (productMass sixth b)
    (productPairs (phasePairs sixth phaseSix (3/8)) (renew sixth b w (3/4))) (m:=2)

def AlignedChannel (b : R → ℝ) (w : Digit → R → ℝ) :=
  ∀ f g, AnyFit b w f → AnyFit b w g →
    ∃ Q : Rotation 2, ∀ x r s, f (x,r)=Q (g (x,s))

theorem no_visible_digit {b : R → ℝ} {w : Digit → R → ℝ}
    (v : Evidence sixth b w)
    (color : R → Digit) (dec : ∀ u r, w u r≠0 → color r=u) :
    ¬ AlignedChannel b w := by
  have live : Function.Surjective color := by
    intro u
    by_contra! ne
    have z : ∀ r, w u r=0 := fun r => Classical.byContradiction fun h => ne r (dec _ _ h)
    have e := v.row u
    simp [z] at e
  obtain ⟨g,hg⟩ := refresh_attains 2 (by decide : 2+1≤Fintype.card Digit) v (3/4)
    color live id dec
  have hi := (phase_cap sixth_pos six_white (show (0:ℝ)<3/8 by norm_num)).1
  have q := dominant_private sixth_pos v.m sixth_total six_law
    (refresh_law v (by norm_num) (by norm_num)) v.mass
    (refresh_psd v (by norm_num) (by norm_num)) (refresh_cap v (by norm_num)) hi
    (by norm_num) hg
  intro al
  exact fixed_nonrotation v.mass (a:=sixth) q.1.1 q.1.1 (q.2 _ q.1)
    (by decide) (al _ _ q.1 q.1)

theorem channel_minimum {answer : Setting × Digit → Y → D}
    (sep : Function.Injective answer) (route : ExactRoute answer A B)
    {b : R → ℝ} {w : Digit → R → ℝ} (v : Evidence sixth b w) (shown : R → A)
    (real : ∀ u r, w u r≠0 → ∃ i t, route.live (i,u) (shown r,t))
    (align : AlignedChannel b w) :
    60≤Fintype.card A*Fintype.card B ∧ 2≤Fintype.card B := by
  have bound := route_capacity route sep
  norm_num [Setting,Digit] at bound
  refine ⟨bound,?_⟩
  by_contra! small
  have thin : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have p (r) : ∃ u, w u r≠0 := by
    by_contra! ne
    have m := v.col r
    simp [ne] at m
    exact (v.m r).ne m
  choose color hc using p
  apply no_visible_digit v color _ align
  intro u r active
  obtain ⟨i,t,h⟩ := real _ r (hc r)
  obtain ⟨j,t',k⟩ := real u r active
  rw [thin.allEq t t'] at h
  exact congrArg Prod.snd (must_separate route sep h k)

theorem actual_channel (t : Bool) (u : Digit) (r : Public) :
    designJoint t u r =
      ∑ i : Setting, if (showPair t (i,u)).1=r then (1/10:ℝ) else 0 := by
  rcases r with ⟨j,x⟩
  rw [sum_eq_single j]
  · simp [designJoint,designPost,showPair]
    split <;> norm_num
  · intro k _ ne
    simp [showPair,ne]
  · simp

theorem channel_achieved {answer : Setting × Digit → Y → D} :
    ∃ route : ExactRoute answer Public Bool,
      (∀ u r, designJoint true u r≠0 → ∃ i t, route.live (i,u) (r,t)) ∧
      Evidence sixth designMass (designJoint true) ∧
      AlignedChannel designMass (designJoint true) ∧
      Fintype.card Public*Fintype.card Bool=60 ∧ Fintype.card Bool=2 := by
  let e := Equiv.ofBijective (showPair true) (consumes_all true)
  refine ⟨perfectRoute answer e,?_,design_valid true,(all_fits_iff true).mpr rfl,
    by decide,by decide⟩
  intro u r active
  have p : pairCell true r.1 u=r.2 := by
    by_contra ne
    simp [designJoint,designPost,ne] at active
  refine ⟨r.1,slot true r.1 u,?_⟩
  change showPair true (r.1,u)=(r,_)
  simp [showPair,p]

end
end Suspension
