import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace ActiveID
noncomputable section
open Finset
open scoped Classical InnerProductSpace

/-! A pure row is a full feasible contingent control plan, including its
terminal decision rule. A column is a world. The number of worlds can be
infinite, only the row space has to be finite here. -/
variable {I : Type} [Fintype I] [Nonempty I]

def evalMix (p : I → ℝ) : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, p i * x i
  map_add' x y := by simp [mul_add, sum_add_distrib]
  map_smul' a x := by simp [mul_sum, mul_left_comm]

def feasible (S : Set (I → ℝ)) (r : ℝ) : Prop :=
  ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ x ∈ S, r ≤ evalMix p x

omit [Nonempty I] in
theorem left_region (r : ℝ) :
    Convex ℝ {x : I → ℝ | ∀ i, x i < r} ∧ IsOpen {x : I → ℝ | ∀ i, x i < r} := by
  constructor
  · intro x hx y hy a b ha hb hab i
    change a * x i + b * y i < r
    rcases ha.eq_or_lt with h|h
    · rw [← h,zero_add] at hab
      simpa [← h,hab] using hy i
    nlinarith [mul_lt_mul_of_pos_left (hx i) h,mul_le_mul_of_nonneg_left (hy i).le hb,
      congrArg (fun z => z*r) hab]
  · rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const

theorem policy_minimax (S : Set (I → ℝ)) (ne : S.Nonempty) (r : ℝ) :
    feasible S r ↔ ∀ x ∈ convexHull ℝ S, ∃ i, r ≤ x i := by
  constructor
  · rintro ⟨p,hp,st,h⟩ x hx
    have sub : S ⊆ {v | r ≤ evalMix p v} := fun v hv => h v hv
    have ge : r ≤ ∑ i, p i * x i :=
      convexHull_min sub (convex_halfSpace_ge (evalMix p).isLinear r) hx
    obtain ⟨i,_,hi⟩ := exists_max_image univ x univ_nonempty
    refine ⟨i,ge.trans ?_⟩
    calc
      _ ≤ ∑ j, p j * x i := sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi j hj) (hp j)
      _ = _ := by rw [← sum_mul,st,one_mul]
  · intro h
    obtain ⟨co,op⟩ := left_region (I:=I) r
    obtain ⟨f,u,left,right⟩ := geometric_hahn_banach_open co op (convex_convexHull ℝ S)
      (Set.disjoint_left.mpr (fun x hx hx' => by
        obtain ⟨i,hi⟩ := h x hx'
        exact (hx i).not_ge hi))
    let e (i : I) : I → ℝ := fun j => if i=j then 1 else 0
    have expand (x : I → ℝ) : f x = ∑ i, f (e i) * x i := by
      have ex : ∑ i, x i • e i = x := by ext j; simp [Finset.sum_apply,e,mul_ite]
      conv => lhs; rw [← ex,map_sum]
      apply sum_congr rfl
      intro i _
      rw [map_smul,smul_eq_mul,mul_comm]
    have nonneg (i : I) : 0 ≤ f (e i) := by
      by_contra! hneg
      let x : I → ℝ := fun _ => r-1
      have hx (j : I) : x j < r := by dsimp [x]; linarith
      have le := left x hx
      let a := (f x-u)/f (e i)
      have pos : 0 < a := div_pos_of_neg_of_neg (by linarith) hneg
      have lt : f (x-a • e i) < u := by
        apply left
        intro j
        change x j-a*e i j < r
        have he : 0 ≤ e i j := by dsimp [e]; split <;> norm_num
        linarith [hx j,mul_nonneg pos.le he]
      rw [map_sub,map_smul,smul_eq_mul,show a*f (e i)=f x-u from
        div_mul_cancel₀ _ hneg.ne] at lt
      linarith
    let D := ∑ i, f (e i)
    have hd : 0 < D := by
      by_contra! bad
      have hz (i : I) : f (e i) = 0 :=
        le_antisymm ((single_le_sum (f:=fun j => f (e j)) (fun j _ => nonneg j)
          (mem_univ i)).trans bad) (nonneg i)
      have lo := left (fun _ => r-1) (by intro; simp)
      obtain ⟨x,hx⟩ := ne
      have hi := right x (subset_convexHull ℝ S hx)
      rw [expand] at lo hi
      simp [hz] at lo hi
      linarith
    have ge : r ≤ u/D := by
      by_contra! bad
      have hi := left (fun _ => u/D) (fun _ => bad)
      rw [expand,← sum_mul] at hi
      change D*(u/D)<u at hi
      rw [mul_div_cancel₀ _ hd.ne'] at hi
      exact lt_irrefl _ hi
    refine ⟨fun i => f (e i)/D,fun i => div_nonneg (nonneg i) hd.le,?_,?_⟩
    · rw [← sum_div]
      exact div_self hd.ne'
    · intro x hx
      apply ge.trans
      have hle := div_le_div_of_nonneg_right (right x (subset_convexHull ℝ S hx)) hd.le
      rw [expand] at hle
      change u/D ≤ ∑ i, f (e i)/D*x i
      simpa only [sum_div,div_mul_eq_mul_div] using hle

variable {P T : Type} [Fintype P] [Nonempty P] [Fintype T]

/-- Test design and a deterministic terminal vote. -/
def votes : (P → T → ℝ) →ₗ[ℝ] ((P × (T → Bool)) → ℝ) where
  toFun x d := ∑ t, x d.1 t * (if d.2 t then 1 else -1)
  map_add' x y := by ext d; simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' a x := by ext d; simp only [Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc,RingHom.id_apply]

omit [Fintype P] [Nonempty P] in
theorem best_vote (x : P → T → ℝ) (r : ℝ) :
    (∃ d, r ≤ votes x d) ↔ ∃ p, r ≤ ∑ t, |x p t| := by
  constructor
  · rintro ⟨⟨p,f⟩,h⟩
    refine ⟨p,h.trans (sum_le_sum fun t _ => ?_)⟩
    change x p t * (if f t then 1 else -1) ≤ |x p t|
    split <;> simp [le_abs_self,neg_le_abs]
  · rintro ⟨p,h⟩
    refine ⟨(p,fun t => decide (0 ≤ x p t)),?_⟩
    change r ≤ ∑ t, x p t * (if decide (0 ≤ x p t) then 1 else -1)
    apply h.trans
    apply sum_le_sum
    intro t _
    by_cases h0 : 0 ≤ x p t
    · simp [h0,abs_of_nonneg h0]
    · simp [h0,abs_of_neg (not_le.mp h0)]

/-- S contains one signed transcript array per world. The SAME mixture of
worlds is used in every control experiment. -/
theorem active_test_iff (S : Set (P → T → ℝ)) (ne : S.Nonempty) (r : ℝ) :
    feasible (votes '' S) r ↔ ∀ x ∈ convexHull ℝ S, ∃ p, r ≤ ∑ t, |x p t| := by
  rw [policy_minimax _ (ne.image votes),← LinearMap.image_convexHull]
  constructor
  · intro h x hx
    exact (best_vote x r).mp (h _ ⟨x,hx,rfl⟩)
  · rintro h _ ⟨x,hx,rfl⟩
    exact (best_vote x r).mpr (h x hx)

#print axioms left_region
#print axioms policy_minimax
#print axioms best_vote
#print axioms active_test_iff

end
end ActiveID
