import Cuts
import Mathlib.Analysis.Convex.Hull

/-! The splice in SAC (5.2), after the common high-site shear.
The side away from the floor is the row side. Unused coordinates are padded.
No limit or price law enters the permutation calculation. -/
namespace Blind
noncomputable section
open Matrix
open scoped Matrix Classical

variable {I J : Type} [Fintype I] [Fintype J]

theorem permuted (M N : Matrix I J ℝ) (r : I ≃ I) (s : J ≃ J)
    (e : ∀ i j, M i j = N (r i) (s j)) : dataOf M = dataOf N := by
  have h : M = reindex r.symm s.symm N := by ext i j; exact e i j
  have g : M * Mᵀ = reindex r.symm r.symm (N*Nᵀ) := by
    ext i j
    change _ = (N * Nᵀ) (r i) (r j)
    simp only [mul_apply,transpose_apply,e]
    exact Equiv.sum_comp s (fun k => N (r i) k * N (r j) k)
  unfold dataOf
  rw [g,charpoly_reindex,h,rank_reindex]

abbrev Raw := Bool × Bool × Bool × Bool
abbrev Seen := Bool × Bool × Bool × Bool × Bool
/-- Entries in order: the u, v, K, M rear variables and the high point. -/
abbrev Mask := Seen

def allowed (m : Mask) : Prop :=
  (m.2.2.1 = true → m.1 = true) ∧ (m.2.2.2.1 = true → m.2.1 = true)

def label (m : Mask) (on : Bool) (a : Raw) : Seen :=
  let (u,v,k,l) := a
  let (s,t,p,q,h) := m
  (s && u, t && v, p && k, q && l, h && (((on && u && v) ^^ k) ^^ l))

def colMove (m : Mask) (a : Raw) : Raw :=
  let (u,v,k,l) := a
  let p := m.2.2.1
  let q := m.2.2.2.1
  (u,v, k ^^ (!p && u && v), l ^^ (p && !q && u && v))

def rowMove (m : Mask) (x : Seen) : Seen :=
  let (u,v,k,l,y) := x
  (u,v,k,l, y ^^ (m.2.2.1 && m.2.2.2.1 && m.2.2.2.2 && u && v))

theorem col_inv (m : Mask) : Function.Involutive (colMove m) := by
  rintro ⟨u,v,k,l⟩
  simp [colMove]

theorem row_inv (m : Mask) : Function.Involutive (rowMove m) := by
  rintro ⟨u,v,k,l,y⟩
  simp [rowMove]

/-- The high label before the shear contains the extra J witness. -/
theorem shear (x k j l : Bool) : ((((x ^^ k) ^^ j) ^^ l) ^^ j) = ((x ^^ k) ^^ l) := by
  revert x k j l
  decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem switch (m : Mask) (hm : allowed m) (a : Raw) :
    rowMove m (label m true a) = label m false (colMove m a) := by
  revert a
  unfold allowed at hm
  revert hm m
  decide

/-- F is the common flattening of the independent J factor and any common
tensor-product padding. The column records all four base variables. -/
def gateMatrix (m : Mask) (on : Bool) (F : Matrix I J ℝ) :
    Matrix (Seen × I) (Raw × J) ℝ :=
  Matrix.of fun r c => if r.1 = label m on c.1 then F r.2 c.2 else 0

theorem gate_data (m : Mask) (hm : allowed m) (F : Matrix I J ℝ) :
    dataOf (gateMatrix m true F) = dataOf (gateMatrix m false F) := by
  let r := (row_inv m).toPerm
  let s := (col_inv m).toPerm
  apply permuted _ _ (r.prodCongr (Equiv.refl I)) (s.prodCongr (Equiv.refl J))
  rintro ⟨x,i⟩ ⟨a,j⟩
  change (if x = label m true a then F i j else 0) =
    (if rowMove m x = label m false (colMove m a) then F i j else 0)
  simp only [← switch m hm a, (row_inv m).injective.eq_iff]

abbrev Plane := ℝ × ℝ

structure Placement where
  U : Set Plane
  V : Set Plane
  K : Set Plane
  M : Set Plane
  top : Plane
  left : K ⊆ convexHull ℝ U
  right : M ⊆ convexHull ℝ V

def sees (f : Plane →ₗ[ℝ] ℝ) (t : ℝ) (S : Set Plane) : Bool := decide (∃ x ∈ S, t < f x)

theorem nested {S T : Set Plane} (h : S ⊆ convexHull ℝ T) (f : Plane →ₗ[ℝ] ℝ) (t : ℝ) :
    sees f t S = true → sees f t T = true := by
  simp only [sees,decide_eq_true_eq]
  rintro ⟨x,hx,ht⟩
  by_contra hn
  have sub : T ⊆ {w | f w ≤ t} := fun y hy => le_of_not_gt (fun he => hn ⟨y,hy,he⟩)
  exact not_le.mpr ht (convexHull_min sub (convex_halfSpace_le f.isLinear t) (h hx))

def visible (P : Placement) (f : Plane →ₗ[ℝ] ℝ) (t : ℝ) : Mask :=
  (sees f t P.U,sees f t P.V,sees f t P.K,sees f t P.M,decide (t < f P.top))

theorem line_data (P : Placement) (f : Plane →ₗ[ℝ] ℝ) (t : ℝ) (F : Matrix I J ℝ) :
    dataOf (gateMatrix (visible P f t) true F) = dataOf (gateMatrix (visible P f t) false F) :=
  gate_data _ ⟨nested P.left f t, nested P.right f t⟩ F

def profile (P : Placement) (F : Matrix I J ℝ) (on : Bool) :=
  fun (f : Plane →ₗ[ℝ] ℝ) (t : ℝ) => dataOf (gateMatrix (visible P f t) on F)

theorem profiles (P : Placement) (F : Matrix I J ℝ) :
    profile P F true = profile P F false := by
  funext f t
  exact line_data P f t F

/-- Observing K, M, top without u or v is not a line cut. This partition
has eight occupied rows for multiplication and four for zero. -/
def outsideMask : Mask := (false,false,true,true,true)

theorem outside_fibres :
    ¬ allowed outsideMask ∧
    (∀ k l y : Bool, ∃ a : Raw, label outsideMask true a = (false,false,k,l,y)) ∧
    (∀ a : Raw, (label outsideMask false a).2.2.2.2 = (a.2.2.1 ^^ a.2.2.2)) := by
  unfold allowed
  decide

end
end Blind
