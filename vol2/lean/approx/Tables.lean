import TwinWorlds

/-! The actual two-view tables of the two worlds differ by a relabelling
that is allowed to depend on the edge. We test entire tables by all functions. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
open scoped BigOperators
variable {S U : Type} [Fintype S] [Fintype U]

def balanced (x : S → U) : Prop := ∀ h : U → ℝ, 𝔼 s, h (x s) = 𝔼 a, h a

def pairTest (x y : S → U) (h : U → U → ℝ) := 𝔼 s, h (x s) (y s)

omit [Fintype U] in
theorem same_tests {w : Triple S U} (hw : cyclic w) (h : U → U → ℝ) :
    pairTest w.y w.z h = pairTest w.x w.y h ∧ pairTest w.z w.x h = pairTest w.x w.y h := by
  obtain ⟨q,hx,hy,hz⟩ := hw
  constructor
  · exact Fintype.expect_equiv q _ _ (fun s => by rw [hx,hy])
  · exact Fintype.expect_equiv (q.trans q) _ _ fun s => by simp only [Equiv.trans_apply,hx,hy,hz]

theorem all_balanced {w : Triple S U} (hw : cyclic w) (hx : balanced w.x) :
    balanced w.x ∧ balanced w.y ∧ balanced w.z := by
  refine ⟨hx,fun h => ?_,fun h => ?_⟩
  · exact (same_tests hw (fun a _ => h a)).1.trans (hx h)
  · exact (same_tests hw (fun a _ => h a)).2.trans (hx h)

theorem unit_comp_iff {x : S → U} (hx : balanced x) (f : U → ℝ) :
    unit (f ∘ x) ↔ unit f := by
  unfold unit energy dotM
  simp only [Function.comp_apply,hx f,hx (fun a => f a * f a)]

variable {A D : Type} [AddCommGroup A] [Fintype A] [Fintype D] [Nonempty D]
  (L : Tour A D)

theorem coherent_bal : balanced (coherent L).x := by
  intro h
  rw [prodAvg,prodAvg (A := A) (B := D),prodAvg h]
  simp only [coherent,prodAvg (A := Edge A D) (B := Edge A D),Fintype.expect_const]

theorem paired (h : Mark A D → Mark A D → ℝ) :
    pairTest (triangle L).x (triangle L).y h =
      pairTest (coherent L).x (coherent L).y (fun a b => h a (flipMark b)) :=
  Fintype.expect_equiv (changeRecord L) _ _ fun _ => rfl

theorem triangle_bal : balanced (triangle L).x := by
  intro h
  exact (paired L (fun a _ => h a)).trans (coherent_bal L h)

theorem relabel_all (h : Mark A D → Mark A D → ℝ) :
    let t := triangle L
    let c := coherent L
    let g := fun a b => h a (flipMark b)
    pairTest t.x t.y h = pairTest c.x c.y g ∧ pairTest t.y t.z h = pairTest c.y c.z g ∧
    pairTest t.z t.x h = pairTest c.z c.x g := by
  intro t c g
  have a := same_tests (triangle_cyclic L) h
  have b := same_tests (coherent_cyclic L) g
  exact ⟨paired L h,a.1.trans ((paired L h).trans b.1.symm),
    a.2.trans ((paired L h).trans b.2.symm)⟩

def linkM (f g : A → ℝ) : ℝ := 𝔼 a, 𝔼 t, f a * g (a + L.step t)

theorem coherent_dot (f g : Mark A D → ℝ) :
    dotM (f ∘ (coherent L).x) (g ∘ (coherent L).y) = linkM L (leftM f) (leftM g) := by
  rw [dotM,prodAvg,prodAvg (A := A) (B := D)]
  unfold linkM leftM row
  refine expect_congr rfl fun a _ => expect_congr rfl fun t _ => ?_
  rw [prodAvg,Fintype.expect_mul_expect]
  rfl

theorem triangle_dot (f g : Mark A D → ℝ) :
    dotM (f ∘ (triangle L).x) (g ∘ (triangle L).y) = linkM L (leftM f) (rightM g) :=
  (paired L (fun a b => f a * g b)).trans (coherent_dot L f (g ∘ flipMark))

omit [Nonempty D] in
theorem link_scale (f g : A → ℝ) (c : ℝ) :
    linkM L (fun a => c * f a) (fun a => c * g a) = c^2 * linkM L f g := by
  unfold linkM
  simp only [mul_expect]
  exact expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => by ring

end
end Approx
