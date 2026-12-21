import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Distribution-free steps for a grouped clip. For (s,b,h) -> (s,h,j)
an arbitrary deterministic head must forget h in the input as error vanishes.
It may still separate the predictions. -/
namespace Stable

variable {Y : Type} [MetricSpace Y]
abbrev Eight (Y : Type) := Bool → Bool → Bool → Y

def GErr (f : Eight Y) (g : Y → Y) (r : ℝ) :=
  ∀ s b h j, dist (g (f s b h)) (f s h j) ≤ r

def GOut (f : Eight Y) (g : Y → Y) (r : ℝ) :=
  ∀ s b h k, dist (g (f s b h)) (g (f s b k)) ≤ r

def GCode (f : Eight Y) (r : ℝ) :=
  ∀ s b h a k, dist (f s b h) (f s a k) ≤ r

variable {f : Eight Y} {g : Y → Y} {r u : ℝ}

theorem input_forget (q : GErr f g r) (s b h k : Bool) :
    dist (f s b h) (f s b k) ≤ 2*r := by
  calc
    _ ≤ dist (f s b h) (g (f s false b)) + dist (g (f s false b)) (f s b k) :=
      dist_triangle _ _ _
    _ ≤ _ := by rw [dist_comm (f s b h)];linarith [q s false b h,q s false b k]

theorem prediction_to_code (q : GErr f g r) (d : GOut f g u) : GCode f (2*r+u) := by
  intro s b h a k
  have t := dist_triangle (f s b h) (g (f s false b)) (f s a k)
  have w := dist_triangle (g (f s false b)) (g (f s false a)) (f s a k)
  rw [dist_comm (f s b h) (g (f s false b))] at t
  linarith only [d s false b a,q s false b h,q s false a k,t,w]

theorem code_to_prediction (q : GErr f g r) (d : GCode f u) : GOut f g (2*r+u) := by
  intro s b h k
  have t := dist_triangle (g (f s b h)) (f s h false) (g (f s b k))
  have w := dist_triangle (f s h false) (f s k false) (g (f s b k))
  rw [dist_comm (f s k false)] at w
  linarith only [d s h false k false,q s b h false,q s b k false,t,w]

theorem grouped_exact :
    (∃ g, GErr f g 0) ↔ ∃ z : Bool → Y, ∀ s b h, f s b h = z s := by
  constructor
  · rintro ⟨g,hg⟩
    have same : GOut f g 0 := by
      intro s b h k
      have q := input_forget hg s b h k
      have eq := dist_le_zero.mp (show dist (f s b h) (f s b k) ≤ 0 by linarith)
      rw [eq,dist_self]
    refine ⟨fun s => f s false false,fun s b h => dist_le_zero.mp ?_⟩
    simpa only [mul_zero,add_zero] using (prediction_to_code hg same s b h false false)
  rintro ⟨z,hz⟩
  exact ⟨id,fun s b h j => by simp [hz]⟩

def uniformlySmall {X : Type} (low : X → ℝ) (property : X → ℝ → Prop) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x, low x < δ → property x ε

theorem grouped_stable {X : Type} (low : X → ℝ) (F : X → Eight Y) (G : X → Y → Y)
    (pred : uniformlySmall low (fun x => GErr (F x) (G x))) :
    uniformlySmall low (fun x => GCode (F x)) ↔
    uniformlySmall low (fun x => GOut (F x) (G x)) := by
  constructor
  · intro h ε p
    obtain ⟨a,ap,ha⟩ := pred (ε/4) (by linarith)
    obtain ⟨b,bp,hb⟩ := h (ε/2) (by linarith)
    refine ⟨min a b,lt_min ap bp,fun x hx => ?_⟩
    rw [lt_min_iff] at hx
    have t := code_to_prediction (ha x hx.1) (hb x hx.2)
    rwa [show 2*(ε/4)+ε/2=ε by ring] at t
  intro h ε p
  obtain ⟨a,ap,ha⟩ := pred (ε/4) (by linarith)
  obtain ⟨b,bp,hb⟩ := h (ε/2) (by linarith)
  refine ⟨min a b,lt_min ap bp,fun x hx => ?_⟩
  rw [lt_min_iff] at hx
  have t := prediction_to_code (ha x hx.1) (hb x hx.2)
  rwa [show 2*(ε/4)+ε/2=ε by ring] at t

theorem grouped_interpolation (inject : Function.Injective
    (fun z : Bool × Bool × Bool => f z.1 z.2.1 z.2.2))
    (a : Bool → Bool → Y) (u : ∀ s b h, dist (a s b) (f s b h) ≤ r) :
    ∃ g, GErr f g r := by
  let e := fun z : Bool × Bool × Bool => f z.1 z.2.1 z.2.2
  let g := fun y => a (Function.invFun e y).1 (Function.invFun e y).2.2
  refine ⟨g,fun s b h j => ?_⟩
  have t : Function.invFun e (f s b h) = (s,b,h) :=
    Function.leftInverse_invFun inject (s,b,h)
  simpa only [g,t] using u s h j

end Stable
