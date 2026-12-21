import SimultaneousGap
import Incidence

/-! Normalized observation matrices, with labels fixed at the left endpoint.
Column permutations suffice for each ordered pair separately. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
open scoped BigOperators
open scoped Matrix
variable {S U : Type} [Fintype S] [Fintype U]

open scoped Classical in
/-- For uniform single-view laws, subtracting 1/d also removes the constant mode.
The affine form allows the raw, normalized and centered matrices in one test. -/
def table (x y : S → U) (a b : ℝ) : Matrix U U ℝ := Matrix.of fun i j =>
  a * pairTest x y (fun u v => if u = i ∧ v = j then 1 else 0) + b

theorem table_relabel {x y x' y' : S → U} (e : U ≃ U)
    (h : ∀ f : U → U → ℝ, pairTest x y f = pairTest x' y' (fun i j => f i (e j)))
    (a b : ℝ) : table x y a b * (table x y a b)ᵀ =
      table x' y' a b * (table x' y' a b)ᵀ := by
  classical
  have ht (i j : U) : table x y a b i (e j) = table x' y' a b i j := by
    simp only [table,Matrix.of_apply,h,e.injective.eq_iff]
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  rw [← Equiv.sum_comp e (fun k => table x y a b i k * table x y a b j k)]
  simp only [ht]

def pairData (w : Triple S U) (a b : ℝ) := (Blind.dataOf (table w.x w.y a b),
  Blind.dataOf (table w.y w.z a b),Blind.dataOf (table w.z w.x a b))

theorem unit_perm (e : U ≃ U) {f : U → ℝ} (hf : unit f) : unit (f ∘ e) :=
  (unit_comp_iff (x := e) (fun _ =>
    Fintype.expect_equiv e _ _ (fun _ => rfl)) f).mpr hf

theorem cyclic_pair_values {w : Triple S U} (hw : cyclic w) (hx : balanced w.x) :
    edgeValues w.y w.z = edgeValues w.x w.y ∧ edgeValues w.z w.x = edgeValues w.x w.y := by
  obtain ⟨_,hy,hz⟩ := all_balanced hw hx
  have e (f g : U → ℝ) : residual w.y w.z f g = residual w.x w.y f g ∧
      residual w.z w.x f g = residual w.x w.y f g := same_tests hw (fun a b => (f a-g b)^2)
  constructor <;> ext r <;> simp only [edgeValues,Set.mem_ofPred_eq,unit_comp_iff hx,
    unit_comp_iff hy,unit_comp_iff hz,(e _ _).1,(e _ _).2]

variable {A D : Type} [AddCommGroup A] [Fintype A] [Fintype D] [Nonempty D]
  (L : Tour A D)

theorem same_pair_data (a b : ℝ) : pairData (triangle L) a b = pairData (coherent L) a b :=
  Prod.ext (Blind.same_data (table_relabel flipMark (fun h => (relabel_all L h).1) _ _))
    (Prod.ext (Blind.same_data (table_relabel flipMark (fun h => (relabel_all L h).2.1) _ _))
              (Blind.same_data (table_relabel flipMark (fun h => (relabel_all L h).2.2) _ _)))

theorem same_edge_values :
    edgeValues (triangle L).x (triangle L).y = edgeValues (coherent L).x (coherent L).y := by
  have ht := all_balanced (triangle_cyclic L) (triangle_bal L)
  have hc := all_balanced (coherent_cyclic L) (coherent_bal L)
  have e (f g : Mark A D → ℝ) : residual (triangle L).x (triangle L).y f g =
      residual (coherent L).x (coherent L).y f (g ∘ flipMark) :=
    paired L (fun a b => (f a - g b)^2)
  ext r
  simp only [edgeValues,Set.mem_ofPred_eq,unit_comp_iff ht.1,unit_comp_iff ht.2.1,
    unit_comp_iff hc.1,unit_comp_iff hc.2.1]
  constructor
  · rintro ⟨f,g,hf,hg,he⟩
    exact ⟨f,g ∘ flipMark,hf,unit_perm _ hg,(e f g).symm.trans he⟩
  · rintro ⟨f,g,hf,hg,he⟩
    exact ⟨f,g ∘ flipMark,hf,unit_perm _ hg,(e f (g ∘ flipMark)).trans he⟩

variable {L} {r : ℝ}

def edgeOpt (w : Triple S U) (b : ℝ) : Prop :=
  IsLeast (edgeValues w.x w.y) b ∧ IsLeast (edgeValues w.y w.z) b ∧
    IsLeast (edgeValues w.z w.x) b

theorem same_separate_optima (hr : Sharp L r) :
    edgeOpt (coherent L) (2-2*r) ∧ edgeOpt (triangle L) (2-2*r) := by
  have hc := all_balanced (coherent_cyclic L) (coherent_bal L)
  have h : IsLeast (edgeValues (coherent L).x (coherent L).y) (2-2*r) := by
    constructor
    · obtain ⟨f,hf,e⟩ := coherent_witness hr
      exact ⟨f,f,(unit_comp_iff hc.1 _).mpr hf,(unit_comp_iff hc.2.1 _).mpr hf,e⟩
    · rintro _ ⟨f,g,hf,hg,rfl⟩
      exact coherent_lower hr ((unit_comp_iff hc.1 _).mp hf) ((unit_comp_iff hc.2.1 _).mp hg)
  have a := cyclic_pair_values (coherent_cyclic L) (coherent_bal L)
  have b := cyclic_pair_values (triangle_cyclic L) (triangle_bal L)
  simp only [edgeOpt,a.1,a.2,b.1,b.2,same_edge_values,and_self]
  exact h

end
end Approx
