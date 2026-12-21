import BranchLoss
import PhysicalGame

/-! The independent choices in Universal now minimize the actual two
branch prediction loss. The factors of 1/2 and 1/m are suppressed. -/
namespace Relations
noncomputable section
open Finset Approx Align Function
open scoped InnerProductSpace Classical

variable {Ω X Y A B : Type} [Fintype Ω] [Fintype A] [Fintype B] {p : Ω → ℝ}
    {x : Ω → X} {y : Ω → Y} {l : Ω → A} {r : Ω → B} {m : ℕ} {a b : ℝ}
    {q : Game (view p x) (view p y) m}

def loss (l : Ω → A) (r : Ω → B) (a b : ℝ)
    (f : Frame (view p x) m) (g : Frame (view p y) m) (P : Pred m) :=
  ∑ j, ((a*onClass p l (useMap P f j) (atEvent (f j))+
         b*onObject p (useMap P f j) (atEvent (g j)))+
        (a*onClass p r (useMap P g j) (atEvent (g j))+
         b*onObject p (useMap P g j) (atEvent (f j))))

def optimum (l : Ω → A) (r : Ω → B) (a b : ℝ) (leg : Pred m → Prop)
    (f : Frame (view p x) m) (g : Frame (view p y) m) :=
  whitened f g ∧ ∃ P, leg P ∧ ∀ (u : Frame (view p x) m) (v : Frame (view p y) m) Q,
    whitened u v → leg Q → loss l r a b f g P ≤ loss l r a b u v Q

theorem available (P : Pred m) (f : Frame (view p x) m) (j : Fin m) :
    FactorsThrough (useMap P f j) x := by
  intro s t h
  have d : signal f s=signal f t := funext fun k => at_factors (f k) h
  simp only [useMap,d]

variable [Nonempty Ω]

theorem replay_loss (h : Sample p x y l r m a b) (d : Drawn l r a b q)
    {f : Frame (view p x) m} {g : Frame (view p y) m} (hf : whitened f g)
    (P : Pred m) :
    loss l r a b f g P = 2*m - predValue q f g P := by
  have s : (2:ℝ)*m=∑ _i : Fin m, (2:ℝ) := by simp [mul_comm]
  rw [loss,s,predValue,d.localWeight,d.switchWeight,d.K,d.L,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [event_loss h.hp h.one h.ab h.hl h.sl h.first q.hu d.left (available P f i)
        (hf.1.norm_eq_one i) (hf.2.norm_eq_one i),
      event_loss h.hp h.one h.ab h.hr h.sr h.second q.hv d.right (available P g i)
        (hf.2.norm_eq_one i) (hf.1.norm_eq_one i)]
  ring

def legalScore (q : Game (view p x) (view p y) m) (leg : Pred m → Prop) :
  Scores (view p x) (view p y) m := fun f g s => ∃ P, leg P ∧ s=predValue q f g P

theorem to_scores (h : Sample p x y l r m a b) (d : Drawn l r a b q)
    (leg : Pred m → Prop) :
    optimum l r a b leg = AtTop (legalScore q leg) := by
  funext f g
  apply propext
  constructor
  · rintro ⟨hf,P,e,best⟩
    refine ⟨hf,_,⟨P,e,rfl⟩,?_⟩
    rintro u v _ hv ⟨Q,w,rfl⟩
    have z := best u v Q hv w
    rwa [replay_loss h d hf,replay_loss h d hv,sub_le_sub_iff_left] at z
  · rintro ⟨hf,_,⟨P,e,rfl⟩,best⟩
    refine ⟨hf,P,e,?_⟩
    intro u v Q hv w
    rw [replay_loss h d hf,replay_loss h d hv,sub_le_sub_iff_left]
    exact best u v _ hv ⟨Q,w,rfl⟩

def DiagAllowed (leg : Pred m → Prop) :=
  ∀ c : Fin m → ℝ, leg (fun w j => c j*w j)

theorem replay_rich (h : Sample p x y l r m a b) (d : Drawn l r a b q)
    {leg : Pred m → Prop} (inc : DiagAllowed leg) :
    Universal q (optimum l r a b leg) ↔ ∃ t, Strict q t := by
  rw [to_scores h d]
  have e : Between q (legalScore q leg) CoordHead := by
    constructor
    · intro f g _
      refine ⟨_,inc (strength q),?_⟩
      have scale {Z : Type} {z : Ω → Z} (u : Frame (view p z) m) (j) :
          useMap (fun w j => strength q j*w j) u j=atEvent (diagOut (strength q) u j) := by
        funext i
        simp [useMap,signal,diagOut,atEvent,mul_div_assoc]
      simp only [predValue,pay,scale,at_value h.hp]
    · rintro f g s w ⟨P,_,hP⟩
      exact (map_between h.hp h.one q).up _ _ _ w ⟨P,hP⟩
  apply scores_iff e
  intro M N _ _ z w he
  exact ⟨all_outputs h.hp h.hl h.sl q.hu d.left M z he.1,
         all_outputs h.hp h.hr h.sr q.hv d.right N w he.2⟩

theorem replay_identity (h : Sample p x y l r m a b) (d : Drawn l r a b q) :
    Universal q (optimum l r a b (· = @id (Fin m → ℝ))) ↔ ∃ t, Strict q t := by
  have score (f : Frame (view p x) m) (g : Frame (view p y) m) (w : whitened f g) :
      loss l r a b f g id=4*m-2*raw q f g := by
    rw [replay_loss h d w]
    have k : (4:ℝ)*m=(2:ℝ)*m+2*m := by ring
    have s : (2:ℝ)*m=∑ _i : Fin m, (2:ℝ) := by simp [mul_comm]
    have ev : predValue q f g id = 2*raw q f g - 2*m := by
      rw [s,raw,mul_sum,← sum_sub_distrib,predValue]
      apply sum_congr rfl
      intro i _
      change utility _ (atEvent (f i))+utility _ (atEvent (g i)) = _
      rw [at_value h.hp,at_value h.hp,value,value,w.1.norm_eq_one,w.2.norm_eq_one,rawRow]
      ring
    rw [ev,k]
    ring
  have e : optimum l r a b (· = @id (Fin m → ℝ)) = RawFit q := by
    funext f g
    apply propext
    constructor
    · rintro ⟨w,P,rfl,best⟩
      refine ⟨w,fun u v h' => ?_⟩
      have k := best u v id h' rfl
      rw [score _ _ w,score _ _ h'] at k
      linarith
    · rintro ⟨w,best⟩
      refine ⟨w,id,rfl,?_⟩
      rintro u v _ hw rfl
      rw [score _ _ w,score _ _ hw]
      linarith [best u v hw]
  rw [e,same_object_identity]

end
end Relations
