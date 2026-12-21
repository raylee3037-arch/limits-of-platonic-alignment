import Tables

/-! Exact scalar optima for arbitrary functions of each terminal's full label.
One orthogonal sign per node is absorbed in the choice of the three functions. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
open scoped BigOperators

variable {S U : Type} [Fintype S]

def residual (x y : S → U) (f g : U → ℝ) : ℝ :=
  𝔼 s, (f (x s) - g (y s))^2

def threeError (w : Triple S U) (f g h : U → ℝ) : ℝ :=
  (residual w.x w.y f g + residual w.y w.z g h + residual w.z w.x h f) / 3

def values (w : Triple S U) : Set ℝ :=
  {b | ∃ f g h : U → ℝ, unit (f ∘ w.x) ∧ unit (g ∘ w.y) ∧ unit (h ∘ w.z) ∧
    threeError w f g h = b}

def edgeValues (x y : S → U) : Set ℝ :=
  {b | ∃ f g : U → ℝ, unit (f ∘ x) ∧ unit (g ∘ y) ∧ residual x y f g = b}

theorem residual_eq {x y : S → U} {f g : U → ℝ} (hf : unit (f ∘ x)) (hg : unit (g ∘ y)) :
    residual x y f g = 2 - 2 * dotM (f ∘ x) (g ∘ y) := by
  have e : residual x y f g = energy (f ∘ x - g ∘ y) := by
    simp only [residual,energy,dotM,Pi.sub_apply,Function.comp_apply,sq]
  rw [e,energy_minus,hf.2,hg.2]
  ring

theorem cyclic_errors {w : Triple S U} (hw : cyclic w) (f g h : U → ℝ) :
    threeError w f g h =
    (residual w.x w.y f g + residual w.x w.y g h + residual w.x w.y h f)/3 := by
  have hy : residual w.y w.z g h = residual w.x w.y g h :=
    (same_tests hw (fun a b => (g a - h b)^2)).1
  have hz : residual w.z w.x h f = residual w.x w.y h f :=
    (same_tests hw (fun a b => (h a - f b)^2)).2
  rw [threeError,hy,hz]

theorem exact_three [Fintype U] {w : Triple S U} (hw : cyclic w) (hx : balanced w.x)
    {b : ℝ} (hi : ∀ f g h, unit f → unit g → unit h → b ≤ threeError w f g h)
    (lo : ∃ f, unit f ∧ residual w.x w.y f f = b) :
    IsLeast (values w) b ∧ ∃ f, unit (f ∘ w.x) ∧ unit (f ∘ w.y) ∧ unit (f ∘ w.z) ∧
      residual w.x w.y f f = b ∧ residual w.y w.z f f = b ∧ residual w.z w.x f f = b := by
  obtain ⟨_,hy,hz⟩ := all_balanced hw hx
  obtain ⟨f,hf,e⟩ := lo
  have a := (unit_comp_iff hx f).mpr hf
  have b' := (unit_comp_iff hy f).mpr hf
  have c := (unit_comp_iff hz f).mpr hf
  have ee := same_tests hw (fun i j => (f i-f j)^2)
  refine ⟨⟨⟨f,f,f,a,b',c,?_⟩,?_⟩,f,a,b',c,e,ee.1.trans e,ee.2.trans e⟩
  · rw [cyclic_errors hw,e]
    ring
  · rintro _ ⟨u,v,z,hu,hv,hz',rfl⟩
    exact hi _ _ _ ((unit_comp_iff hx _).mp hu) ((unit_comp_iff hy _).mp hv)
      ((unit_comp_iff hz _).mp hz')

variable {A D : Type} [AddCommGroup A] [Fintype A] [Fintype D] [Nonempty D]
  (L : Tour A D)

structure Sharp (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  bound : ∀ f g : A → ℝ, (𝔼 a, f a) = 0 → (𝔼 a, g a) = 0 →
    2 * linkM L f g ≤ r * (energy f + energy g)
  attain : ∃ g : A → ℝ, unit g ∧ linkM L g g = r

variable {L} {r : ℝ}

theorem coherent_residual {f g : Mark A D → ℝ} (hf : unit f) (hg : unit g) :
    residual (coherent L).x (coherent L).y f g = 2 - 2 * linkM L (leftM f) (leftM g) := by
  obtain ⟨hx,hy,_⟩ := all_balanced (coherent_cyclic L) (coherent_bal L)
  rw [residual_eq ((unit_comp_iff hx _).mpr hf) ((unit_comp_iff hy _).mpr hg),coherent_dot]

theorem triangle_residual {f g : Mark A D → ℝ} (hf : unit f) (hg : unit g) :
    residual (triangle L).x (triangle L).y f g = 2 - 2 * linkM L (leftM f) (rightM g) := by
  obtain ⟨hx,hy,_⟩ := all_balanced (triangle_cyclic L) (triangle_bal L)
  rw [residual_eq ((unit_comp_iff hx _).mpr hf) ((unit_comp_iff hy _).mpr hg),triangle_dot]

theorem coherent_lower (hr : Sharp L r) {f g : Mark A D → ℝ} (hf : unit f) (hg : unit g) :
    2 - 2*r ≤ residual (coherent L).x (coherent L).y f g := by
  rw [coherent_residual hf hg]
  have a : energy (leftM f) ≤ 1 := (row_le f).trans hf.2.le
  have b : energy (leftM g) ≤ 1 := (row_le g).trans hg.2.le
  have h := hr.bound _ _ (left_center hf) (left_center hg)
  linarith only [h,mul_le_mul_of_nonneg_left (add_le_add a b) hr.nonneg]

theorem coherent_witness (hr : Sharp L r) :
    ∃ f, unit f ∧ residual (coherent L).x (coherent L).y f f = 2 - 2*r := by
  obtain ⟨g,hg,e⟩ := hr.attain
  refine ⟨oneSide D g,one_unit D hg,?_⟩
  rw [coherent_residual (one_unit D hg) (one_unit D hg),left_one,e]

theorem triangle_witness (hr : Sharp L r) :
    ∃ f, unit f ∧ residual (triangle L).x (triangle L).y f f = 2 - r := by
  obtain ⟨g,hg,e⟩ := hr.attain
  refine ⟨bothSides D g,both_unit D hg,?_⟩
  rw [triangle_residual (both_unit D hg) (both_unit D hg),left_both hg,right_both hg,
    link_scale,half_sq,e]
  ring

theorem coherent_three (hr : Sharp L r) {f g h : Mark A D → ℝ}
    (hf : unit f) (hg : unit g) (hh : unit h) : 2 - 2*r ≤ threeError (coherent L) f g h := by
  rw [cyclic_errors (coherent_cyclic L)]
  linarith only [coherent_lower hr hf hg,coherent_lower hr hg hh,coherent_lower hr hh hf]

theorem triangle_three (hr : Sharp L r) {f g h : Mark A D → ℝ}
    (hf : unit f) (hg : unit g) (hh : unit h) : 2 - r ≤ threeError (triangle L) f g h := by
  rw [cyclic_errors (triangle_cyclic L),triangle_residual hf hg,
    triangle_residual hg hh,triangle_residual hh hf]
  have t (u v : Mark A D → ℝ) (hu : unit u) (hv : unit v) :=
    hr.bound _ _ (left_center hu) (right_center hv)
  have b := add_le_add (add_le_add (split_budget hf) (split_budget hg)) (split_budget hh)
  linarith only [t f g hf hg,t g h hg hh,t h f hh hf,mul_le_mul_of_nonneg_left b hr.nonneg]

def flatOpt (w : Triple S U) (b : ℝ) : Prop :=
  IsLeast (values w) b ∧ ∃ f, unit (f ∘ w.x) ∧ unit (f ∘ w.y) ∧ unit (f ∘ w.z) ∧
    residual w.x w.y f f = b ∧ residual w.y w.z f f = b ∧ residual w.z w.x f f = b

theorem simultaneous_gap (hr : Sharp L r) :
    flatOpt (coherent L) (2-2*r) ∧ flatOpt (triangle L) (2-r) :=
  ⟨exact_three (coherent_cyclic L) (coherent_bal L) (fun _ _ _ => coherent_three hr)
    (coherent_witness hr),
   exact_three (triangle_cyclic L) (triangle_bal L) (fun _ _ _ => triangle_three hr)
    (triangle_witness hr)⟩

end
end Approx
