import Margins

/-! A fourth site attached by a d-state wire. The first site holds two indices.
We give coordinates of all seven flattenings, without a planarity assumption. -/
namespace Blind
noncomputable section
open Finset
open scoped Matrix

abbrev Quad (I : Type) := (I × I) → I → I → I → ℝ
variable {I J R Y : Type} [Fintype I] [Fintype R] [Fintype Y]

def fourCuts (W : Quad I) :=
  (dataOf (Matrix.of (fun (x : I × I) (v : I × I × I) => W x v.2.1 v.2.2 v.1)),
   dataOf (Matrix.of (fun b (v : (I × I) × I × I) => W (v.2.1,v.1.1) b v.2.2 v.1.2)),
   dataOf (Matrix.of (fun c (v : (I × I) × I × I) => W (v.2.1,v.1.1) v.2.2 c v.1.2)),
   dataOf (Matrix.of (fun t (v : (I × I) × I × I) => W (v.1.2,v.1.1) v.2.1 v.2.2 t)),
   dataOf (Matrix.of (fun (x : (I × I) × I) (v : Unit × I × I) => W x.1 v.2.1 v.2.2 x.2)),
   dataOf (Matrix.of (fun (x : I × I) (v : I × I × I) => W (v.2.1,v.1) x.1 v.2.2 x.2)),
   dataOf (Matrix.of (fun (x : I × I) (v : I × I × I) => W (v.2.1,v.1) v.2.2 x.1 x.2)))

def extra (T : Tri I) (g : R → Y → I) (w : R → Y → ℝ) :
    Matrix R (Y × I × I) ℝ := Matrix.of fun x v => w x v.1 * T (g x v.1) v.2.1 v.2.2

omit [Fintype R] in
theorem extra_gram (T : Tri I) (g : R → Y → I) (w : R → Y → ℝ) (x y : R) :
    (extra T g w * (extra T g w)ᵀ) x y =
    ∑ r, (w x r * w y r) * gram T (g x r) (g y r) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, extra, Matrix.of_apply,
    Fintype.sum_prod_type, gram_eval,mul_sum,mul_assoc,mul_left_comm]

theorem extra_data {T V : Tri I} (h : gram T = gram V) (g : R → Y → I) (w : R → Y → ℝ) :
    dataOf (extra T g w) = dataOf (extra V g w) := by
  apply same_data
  ext x y
  rw [extra_gram,extra_gram,h]

variable [DecidableEq I]

def lift4 (T : Tri I) : Quad I := fun x b c t => delta x.2 t * T x.1 b c

theorem seven {T V : Tri I} (h : grams T = grams V) :
    fourCuts (lift4 T) = fourCuts (lift4 V) := by
  simp only [grams,Prod.mk.injEq] at h
  simp only [fourCuts,Prod.mk.injEq]
  exact ⟨extra_data h.1 (fun (x : I × I) _ => x.1) (fun x t => delta x.2 t),
    extra_data h.2.1 (fun b (_ : I × I) => b) (fun _ v => delta v.1 v.2),
    extra_data h.2.2 (fun c (_ : I × I) => c) (fun _ v => delta v.1 v.2),
    extra_data h.1 (fun _ (v : I × I) => v.2) (fun t v => delta v.1 t),
    extra_data h.1 (fun (x : (I × I) × I) (_ : Unit) => x.1.1) (fun x _ => delta x.1.2 x.2),
    extra_data h.2.1 (fun (x : I × I) _ => x.1) (fun x s => delta s x.2),
    extra_data h.2.2 (fun (x : I × I) _ => x.1) (fun x s => delta s x.2)⟩

def fourPairs (W : Quad I) :=
  ((fun x b => ∑ t, ∑ c, W x b c t ^ 2),
   (fun x c => ∑ t, ∑ b, W x b c t ^ 2),
   (fun x t => ∑ b, ∑ c, W x b c t ^ 2),
   (fun b c => ∑ s, ∑ t, ∑ a, W (a,s) b c t ^ 2),
   (fun b t => ∑ s, ∑ c, ∑ a, W (a,s) b c t ^ 2),
   (fun c t => ∑ s, ∑ b, ∑ a, W (a,s) b c t ^ 2))

theorem six {T V : Tri I} (h : pairs T = pairs V) :
    fourPairs (lift4 T) = fourPairs (lift4 V) := by
  simp only [pairs,Prod.mk.injEq] at h
  have hab (a b : I) : (∑ c, T a b c ^ 2) = ∑ c, V a b c ^ 2 := congrFun (congrFun h.1 a) b
  have hac (a c : I) : (∑ b, T a b c ^ 2) = ∑ b, V a b c ^ 2 := congrFun (congrFun h.2.1 a) c
  have hbc (b c : I) : (∑ a, T a b c ^ 2) = ∑ a, V a b c ^ 2 := congrFun (congrFun h.2.2 b) c
  simp only [fourPairs,lift4,mul_pow,← mul_sum,hab,hac,hbc]

def ev4 (W : Quad I) (x : I × I → ℝ) (y z w : I → ℝ) :=
  ∑ a, ∑ b, ∑ c, ∑ s, ∑ t, x (a,s) * y b * z c * w t * W (a,s) b c t

def Gets4 (W : Quad I) (J : Type) [DecidableEq J] : Prop :=
  ∃ (A : J → I × I → ℝ) (B C D : J → I → ℝ),
    ∀ i j k l, ev4 W (A i) (B j) (C k) (D l) = unit3 i j k * delta i l

theorem merge (T : Tri I) (x : I × I → ℝ) (y z w : I → ℝ) :
    ev4 (lift4 T) x y z w = ev T (fun a => ∑ s, x (a,s)*w s) y z := by
  simp [ev4,lift4,delta,mul_ite,ev,mul_sum,mul_left_comm,mul_comm]

theorem merge_back {T : Tri I} [DecidableEq J] (h : Gets4 (lift4 T) J) : Gets T J := by
  obtain ⟨A,B,C,D,h⟩ := h
  refine ⟨fun i a => ∑ s, A i (a,s)*D i s,B,C,?_⟩
  intro i j k
  rw [← merge,h]
  simp [delta]

theorem extend_gets {T : Tri I} [DecidableEq J] (h : Gets T J) (e : J ↪ I) :
    Gets4 (lift4 T) J := by
  obtain ⟨A,B,C,h⟩ := h
  refine ⟨fun i x => A i x.1 * delta (e i) x.2, B, C, fun i => delta (e i), ?_⟩
  intro i j k l
  rw [merge]
  by_cases eq : i = l
  · subst l
    simpa [delta, mul_ite,ite_mul] using h i j k
  · simp [ev,delta,mul_ite,e.injective.eq_iff,eq]

theorem four_result {z : I} {B C : Sq I} (p : Pair z B C) (hd : 4 ≤ Fintype.card I) :
    let T := lift4 (both B C (heavy z))
    let V := lift4 (both B C (cw z))
    fourCuts T = fourCuts V ∧ fourPairs T = fourPairs V ∧
    Gets4 T I ∧ Gets4 V (Fin 3) ∧ ¬ Gets4 V (Fin 4) := by
  have hg := swap_grams (mix_grams p.left.cols (swap_grams
    (mix_grams p.right.cols (equal_grams z))))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3) ≤ Fintype.card I by rw [Fintype.card_fin]; omega)
  refine ⟨seven hg, six (congrArg Prod.snd (indistinguishable p)), ?_, ?_, ?_⟩
  · exact extend_gets ((both_gets p.left.cols p.right.cols _ _).mpr
      (heavy_gets z (by omega))) (Function.Embedding.refl I)
  · exact extend_gets ((both_gets p.left.cols p.right.cols _ _).mpr (cw_three z hd)) e
  · exact fun h => cw_no_four z ((both_gets p.left.cols p.right.cols _ _).mp (merge_back h))

end
end Blind
