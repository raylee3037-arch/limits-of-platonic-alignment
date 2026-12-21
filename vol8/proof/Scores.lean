import SameObject

/-! Transfer to uncentered predictor outputs. A legal score may use
one single nonlinear function at both cues. Subtracting each cue's
mean gives a bound, even if the new functions are not a single head. -/
namespace Relations
noncomputable section
open Finset
open scoped InnerProductSpace
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ}

abbrev Scores (E F : Type) (m : ℕ) := Frame E m → Frame F m → ℝ → Prop

def AtTop (s : Scores E F m) (f : Frame E m) (g : Frame F m) :=
  whitened f g ∧ ∃ r, s f g r ∧ ∀ a b t, whitened a b → s a b t → t≤r

structure Between (p : Game E F m) (s : Scores E F m) (h : Head E F m) : Prop where
  down : ∀ f g, whitened f g → s f g (pay p f g (diagOut (strength p) f) (diagOut (strength p) g))
  up : ∀ f g r, whitened f g → s f g r → ∃ z w, h f g z w ∧ r≤pay p f g z w

variable {p : Game E F m} {s : Scores E F m} {h : Head E F m}

theorem sandwich_best (e : Between p s h) {r : ℝ} (z : Strict p r) :
    AllAnchored p (AtTop s) := by
  have base : whitened p.u p.v := ⟨p.hu,p.hv⟩
  constructor
  · refine ⟨base,_,e.down _ _ base,?_⟩
    intro f g l w hl
    obtain ⟨u,v,_,hv⟩ := e.up f g l w hl
    rw [reference_pay]
    exact hv.trans (pay_expose z f g u v w).1
  · rintro f g ⟨w,l,a,b⟩
    obtain ⟨u,v,_,hv⟩ := e.up _ _ _ w a
    have test := (b _ _ _ base (e.down _ _ base)).trans hv
    rw [reference_pay] at test
    exact (pay_expose z f g u v w).2 test

theorem sandwich_necessary (e : Between p s h) (cls : WholeHead p h)
    (ok : Universal p (AtTop s)) : NoRival p := by
  obtain ⟨x,y,mx⟩ := ok.1
  obtain ⟨v,av,bv⟩ := mx.2
  obtain ⟨z,w,hz,upper⟩ := e.up _ _ _ mx.1 av
  have limit := upper.trans (requested_pay p cls (ok.2.1 _ _ mx) hz)
  have wb : whitened p.u p.v := ⟨p.hu,p.hv⟩
  have base : AtTop s p.u p.v := by
    refine ⟨wb,_,e.down _ _ wb,?_⟩
    intro a b t h1 h2
    rw [reference_pay]
    exact (bv _ _ _ h1 h2).trans limit
  intro f g wf strong
  apply ok.2.2 _ _ _ _ base
  refine ⟨wf,_,e.down _ _ wf,?_⟩
  intro a b t h1 h2
  refine ((bv _ _ _ h1 h2).trans limit).trans ?_
  unfold pay diagOut
  apply sum_le_sum
  intro i _
  rw [pay_row_diag p (wf.1.norm_eq_one i) (wf.2.norm_eq_one i)]
  nlinarith only [mul_le_mul_of_nonneg_left (strong i) (strength_pos p i).le]

theorem scores_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (e : Between p s h) (cls : WholeHead p h) :
    Universal p (AtTop s) ↔ ∃ r, Strict p r :=
  ⟨fun ok => necessary_strict (sandwich_necessary e cls ok),
    fun ⟨_,z⟩ => universal_of_anchored (sandwich_best e z)⟩

end
end Relations
