import Reading

/-! Finite nonlinear heads evaluated on actual scalar functions at each
event. The two cues share a single map with no direct access to the cue. -/
namespace Relations
noncomputable section
open Finset Align Approx Function
open scoped InnerProductSpace

variable {Ω X Y A B : Type} [Fintype Ω] {p : Ω → ℝ} {x : Ω → X} {y : Ω → Y} {m : ℕ}

def utility (t : view p x) (q : Ω → ℝ) :=
  ∑ i, p i * (2*atEvent t i*q i-q i^2)

theorem at_value (hp : ∀ i, 0<p i) (t z : view p x) :
    utility t (atEvent z) = value t z := by
  rw [value,← real_inner_self_eq_norm_sq,at_inner hp,at_inner hp,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem drop_mean (hp : ∀ i, 0<p i) (one : ∑ i, p i=1) {q : Ω → ℝ}
    (t z : view p x) {d : ℝ} (e : ∀ i, q i = atEvent z i+d) :
    utility t q = value t z - d^2 := by
  have h (i) : p i * (2*atEvent t i*q i-q i^2) =
      p i * (2*atEvent t i*atEvent z i-atEvent z i^2) +
      2*d*(p i*atEvent t i)-2*d*(p i*atEvent z i)-d^2*p i := by
    rw [e];ring
  conv_rhs => rw [← at_value hp]
  simp only [utility,h,sum_sub_distrib,sum_add_distrib,← mul_sum,one,at_center hp]
  ring

def CoordHead : Head (view p x) (view p y) m := fun f g z w =>
  (∀ j, FactorsThrough (atEvent (z j)) (signal f)) ∧
  (∀ j, FactorsThrough (atEvent (w j)) (signal g))

theorem all_outputs [Nonempty Ω] [Fintype A]
    (hp : ∀ i, 0<p i) {l : Ω → A} (ho : Surjective l) (sz : Fintype.card A=m+1)
    {u : Frame (view p x) m} (hu : Orthonormal ℝ u) (e : FactorsThrough (signal u) l)
    (R : Ax m) (z : Frame (view p x) m)
    (h : ∀ j, FactorsThrough (atEvent (z j)) (signal (act R u))) :
    ∃ M, z=act M u := by
  refine ⟨coord u z,?_⟩
  funext j
  have g : FactorsThrough (atEvent (z j)) l := by
    intro i k hi
    apply h j
    funext a
    simp only [signal_act,e hi]
  exact (all_class_functions hp ho sz hu e (z j) g).symm

abbrev Pred (m : ℕ) := (Fin m → ℝ) → (Fin m → ℝ)
def useMap (P : Pred m) (f : Frame (view p x) m) (j : Fin m) (i : Ω) := P (signal f i) j
def predValue (a : Game (view p x) (view p y) m) (f : Frame (view p x) m)
    (g : Frame (view p y) m) (P : Pred m) :=
  ∑ j, (utility (nextCue a.u a.K a.a a.b (f j) (g j)) (useMap P f j) +
        utility (nextCue a.v a.L a.a a.b (g j) (f j)) (useMap P g j))

def singleMap (a : Game (view p x) (view p y) m) :
    Scores (view p x) (view p y) m := fun f g r => ∃ P, r=predValue a f g P

theorem centered_map (hp : ∀ i, 0<p i) (one : ∑ i, p i=1) (P : Pred m)
    (f : Frame (view p x) m) :
    ∃ z : Frame (view p x) m, (∀ j, FactorsThrough (atEvent (z j)) (signal f)) ∧
      ∀ j (t : view p x), utility t (useMap P f j) ≤ value t (z j) := by
  let d (j) := ∑ i, p i*useMap P f j i
  have h (j) : ∃ z : view p x, atEvent z=fun i => useMap P f j i - d j := by
    apply lift_factor hp
    · simp only [mul_sub,sum_sub_distrib,← sum_mul,one,one_mul,d,sub_self]
    · intro i k e
      have q : signal f i=signal f k := funext fun r => at_factors (f r) e
      simp only [useMap,q]
  choose z hz using h
  refine ⟨z,fun j i k he => ?_,fun j t => ?_⟩
  · simp only [hz,useMap,he]
  · have e (i) : useMap P f j i = atEvent (z j) i + d j := by
      simp only [hz,sub_add_cancel]
    rw [drop_mean hp one t (z j) e]
    exact sub_le_self _ (sq_nonneg _)

theorem map_between (hp : ∀ i, 0<p i) (one : ∑ i, p i=1)
    (a : Game (view p x) (view p y) m) : Between a (singleMap a) CoordHead := by
  constructor
  · intro f g _
    let P : Pred m := fun b j => strength a j * b j
    have scale {Z : Type} {q : Ω → Z} (u : Frame (view p q) m) (j) :
        useMap P u j=atEvent (diagOut (strength a) u j) := by
      funext i
      simp [useMap,P,signal,diagOut,atEvent,mul_div_assoc]
    refine ⟨P,?_⟩
    simp only [predValue,pay,scale,at_value hp]
  · rintro f g _ _ ⟨P,rfl⟩
    obtain ⟨z,hz,q⟩ := centered_map hp one P f
    obtain ⟨w,hw,r⟩ := centered_map hp one P g
    exact ⟨z,w,⟨hz,hw⟩,sum_le_sum fun j _ => add_le_add (q j _) (r j _)⟩

theorem finite_shared_head [Nonempty Ω] [Fintype A] [Fintype B]
    (hp : ∀ i, 0<p i) (one : ∑ i, p i=1)
    (a : Game (view p x) (view p y) m) {l : Ω → A} {r : Ω → B}
    (hl : Surjective l) (hr : Surjective r) (sl : Fintype.card A=m+1) (sr : Fintype.card B=m+1)
    (u : FactorsThrough (signal a.u) l) (v : FactorsThrough (signal a.v) r) :
    Universal a (AtTop (singleMap a)) ↔ ∃ R, Strict a R := by
  apply scores_iff (map_between hp one a)
  intro M N _ _ z w h
  exact ⟨all_outputs hp hl sl a.hu u M z h.1,all_outputs hp hr sr a.hv v N w h.2⟩

end
end Relations
