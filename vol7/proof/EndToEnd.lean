import Refresh
import PrivatePlane
import Sixty
import ClockSix
/-! The two concrete 180-symbol problems. Only the wiring parameter
changes. The conclusion uses all optimizers of Approx.positiveCost. -/
namespace Suspension
noncomputable section
open Finset Align Approx Platonic

def actualMass := productMass sixth designMass
def tagLaw (rotate : Bool) := renew sixth designMass (designJoint rotate) (3/4)
def actualPairs (rotate : Bool) := productPairs (phasePairs sixth phaseSix (3/8)) (tagLaw rotate)
def TrainedSix (rotate : Bool) := FitsLoss actualMass (actualPairs rotate) (m:=2)

theorem design_valid (t : Bool) : Evidence sixth designMass (designJoint t) := by
  refine ⟨fun i => (sixth_pos i).le,fun r => by norm_num [designMass],
    by norm_num [designMass],?_,design_reverse t,?_⟩
  · intro i r
    unfold designJoint designPost
    split <;> norm_num
  · intro r
    simp only [sixth,designJoint,← mul_sum,design_row,designMass]
    norm_num

theorem real_pairs (t : Bool) : PositivePairs actualMass (actualPairs t) :=
  parallel_law six_law (refresh_law (design_valid t) (by norm_num) (by norm_num))

theorem rotating_trains :
    TrainedSix true (phaseSix ∘ Prod.fst) ∧
    ∀ f, TrainedSix true f → Rotates f (phaseSix ∘ Prod.fst) := by
  have upper : UpperAt designMass (tagLaw true) (3/10) := by
    have a : Below designMass (designPost true) (2/5) :=
      fun f e => (isotropic_energy design_moment f e).le
    have h := (design_equivalence (t:=true) (z:=2/5) (by norm_num)).mp a
    norm_num at h
    exact h
  have v := design_valid true
  exact dominant_phase sixth_pos v.m six_white (by norm_num) six_law
    (refresh_law v (by norm_num) (by norm_num)) v.mass
    (refresh_psd v (by norm_num) (by norm_num)) upper (by norm_num)

theorem static_trains :
    (∃ f, TrainedSix false f) ∧ ∀ f, TrainedSix false f → PrivateOnly designMass f := by
  have v := design_valid false
  have c (u : Digit) (r : Public) (live : designJoint false u r≠0) :
      Prod.snd r=pairCell false 0 u := by
    unfold designJoint designPost at live
    split at live
    next h => exact h.symm
    next => simp at live
  obtain ⟨g,hg⟩ := refresh_attains 2 (by decide : 2+1≤Fintype.card (Fin 3)) v (3/4)
    Prod.snd (fun t => ⟨(0,t),rfl⟩) (pairCell false 0) c
  have hi := (phase_cap sixth_pos six_white (show (0:ℝ)<3/8 by norm_num)).1
  have q := dominant_private sixth_pos v.m sixth_total six_law
    (refresh_law v (by norm_num) (by norm_num)) v.mass
    (refresh_psd v (by norm_num) (by norm_num)) (refresh_cap v (by norm_num)) hi
    (by norm_num) hg
  exact ⟨⟨_,q.1⟩,q.2⟩

theorem static_distance {f g} (wf : TrainedSix false f) (wg : TrainedSix false g)
    (Q : Rotation 2) :
    jointError sixth designMass f g Q=4 := by
  have e := independent_gap (design_valid false).mass (a:=sixth) wf.1 wg.1
    (static_trains.2 f wf) Q
  norm_num at e
  exact e

theorem experiments_live (t : Bool) : ∃ f, TrainedSix t f := by
  cases t
  · exact static_trains.1
  · exact ⟨_,rotating_trains.1⟩

/-- End-to-end criterion including all choices of optimal pair, both
independent transcripts, and ONE rotation for all phase values. -/
theorem all_fits_iff (t : Bool) :
    (∀ f g, TrainedSix t f → TrainedSix t g →
      ∃ Q : Rotation 2, ∀ x r s, f (x,r)=Q (g (x,s))) ↔ t=true := by
  cases t
  · refine iff_of_false ?_ (by decide)
    intro h
    obtain ⟨f,hf⟩ := static_trains.1
    exact fixed_nonrotation (design_valid false).mass (a:=sixth) hf.1 hf.1
      (static_trains.2 f hf) (by decide) (h f f hf hf)
  · refine ⟨fun _ => rfl,fun _ f g hf hg => ?_⟩
    obtain ⟨A,u⟩ := rotating_trains.2 f hf
    obtain ⟨B,v⟩ := rotating_trains.2 g hg
    refine ⟨B.symm.trans A,fun x r s => ?_⟩
    simp [u,v]

theorem three_independent (t : Bool) :
    (∀ f : Fin 3 → Digit × Public → Vec 2, (∀ i, TrainedSix t (f i)) →
      ∃ Q : Fin 3 → Rotation 2, ∀ i j x r s, Q i (f i (x,r))=Q j (f j (x,s))) ↔ t=true := by
  constructor
  · intro h
    apply (all_fits_iff t).mp
    intro u v wu wv
    let f := fun i : Fin 3 => if i=0 then u else v
    have m (i : Fin 3) : TrainedSix t (f i) := by unfold f;split <;> assumption
    obtain ⟨Q,w⟩ := h f m
    refine ⟨(Q 1).trans (Q 0).symm,fun x r s => ?_⟩
    have e := w 0 1 x r s
    norm_num [f] at e
    rw [LinearIsometryEquiv.trans_apply,← e,LinearIsometryEquiv.symm_apply_apply]
  · intro h f hf
    subst t
    choose A u using fun i => rotating_trains.2 _ (hf i)
    exact ⟨fun i => (A i).symm,fun i j x r s => by simp [u]⟩

end
end Suspension
