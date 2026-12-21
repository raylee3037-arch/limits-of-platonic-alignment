import Tables
import Cuts

/-! Nonnegative indicator tensors, with the cut convention of project 002.
Each missing label is determined by the other two. The same proof applies
to any common scalar multiple of the two indicators. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
open scoped BigOperators
open Function
open scoped Matrix
variable {S U : Type} [Fintype S] [Fintype U]

open scoped Classical in
def tensor (x y z : S → U) (c : ℝ) : Blind.Tri U :=
  fun a b d => if ∃ s, x s = a ∧ y s = b ∧ z s = d then c else 0

def incidence (w : Triple S U) (c : ℝ) := tensor w.x w.y w.z c

open scoped Classical in
omit [Fintype U] in
theorem tensor_at {x y z : S → U} (hi : Injective (fun s => (y s,z s))) (c : ℝ)
    (a : U) (s : S) : tensor x y z c a (y s) (z s) = if x s = a then c else 0 := by
  have e : (∃ t, x t = a ∧ y t = y s ∧ z t = z s) ↔ x s = a := by
    constructor
    · rintro ⟨t,h,k,l⟩
      exact (hi (Prod.ext k l) : t = s) ▸ h
    · exact fun h => ⟨s,h,rfl,rfl⟩
  simp only [tensor,e]

open scoped Classical in
theorem indicator_gram {x y z : S → U} (hi : Injective (fun s => (y s,z s))) (c : ℝ)
    (a b : U) : Blind.gram (tensor x y z c) a b =
    ∑ s, (if x s = a then c else 0) * (if x s = b then c else 0) := by
  rw [Blind.gram_eval,← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective _ hi _ _ (fun t ht => ?_) (fun s => ?_)
  · have ha : ¬ ∃ s, x s = a ∧ y s = t.1 ∧ z s = t.2 := by
      rintro ⟨s,_,h,k⟩
      exact ht ⟨s,Prod.ext h k⟩
    simp [tensor,ha]
  · dsimp only
    rw [tensor_at hi,tensor_at hi]

theorem balanced_sums {x x' : S → U} (hx : balanced x) (hx' : balanced x') (f : U → ℝ) :
    ∑ s, f (x s) = ∑ s, f (x' s) := by
  have e := (hx f).trans (hx' f).symm
  rw [← Fintype.card_mul_expect,← Fintype.card_mul_expect,e]

theorem same_gram {x y z x' y' z' : S → U} (hx : balanced x) (hx' : balanced x')
    (hi : Injective (fun s => (y s,z s))) (hi' : Injective (fun s => (y' s,z' s))) (c : ℝ) :
    Blind.gram (tensor x y z c) = Blind.gram (tensor x' y' z' c) := by
  classical
  ext a b
  rw [indicator_gram hi,indicator_gram hi']
  exact balanced_sums hx hx' fun i => (if i = a then c else 0) * (if i = b then c else 0)

omit [Fintype U] in
theorem tensor_perm (w : Triple S U) (c : ℝ) :
    Blind.second (incidence w c) = tensor w.y w.x w.z c ∧
    Blind.third (incidence w c) = tensor w.z w.x w.y c := by
  constructor <;> funext i j k <;> simp only [Blind.second,Blind.third,incidence,tensor]
  · have e : (∃ s, w.x s = j ∧ w.y s = i ∧ w.z s = k) ↔
        ∃ s, w.y s = i ∧ w.x s = j ∧ w.z s = k :=
      exists_congr fun _ => and_left_comm
    split_ifs with h₁ h₂ h₃
    · rfl
    · exact (h₂ (e.mp h₁)).elim
    · exact (h₁ (e.mpr h₃)).elim
    · rfl
  · have e : (∃ s, w.x s = j ∧ w.y s = k ∧ w.z s = i) ↔
        ∃ s, w.z s = i ∧ w.x s = j ∧ w.y s = k := by
      apply exists_congr
      intro s
      rw [← and_assoc,and_comm]
    split_ifs with h₁ h₂ h₃
    · rfl
    · exact (h₂ (e.mp h₁)).elim
    · exact (h₁ (e.mpr h₃)).elim
    · rfl

omit [Fintype S] [Fintype U] in
theorem swap_inj {x z : S → U} (hi : Injective (fun s => (z s,x s))) :
    Injective (fun s => (x s,z s)) := fun _ _ e => hi (congrArg Prod.swap e)

variable {A D : Type} [AddCommGroup A] [Fintype A] [Fintype D] [Nonempty D]
  (L : Tour A D)

theorem twin_grams (c : ℝ) :
    Blind.grams (incidence (coherent L) c) = Blind.grams (incidence (triangle L) c) := by
  obtain ⟨cx,cy,cz⟩ := all_balanced (coherent_cyclic L) (coherent_bal L)
  obtain ⟨tx,ty,tz⟩ := all_balanced (triangle_cyclic L) (triangle_bal L)
  obtain ⟨c₁,c₂,c₃⟩ := cyclic_inj (coherent_cyclic L) (coherent_inj L)
  obtain ⟨t₁,t₂,t₃⟩ := cyclic_inj (triangle_cyclic L) (triangle_inj L)
  rw [Blind.grams,Blind.grams,(tensor_perm (coherent L) c).1,(tensor_perm (coherent L) c).2,
    (tensor_perm (triangle L) c).1,(tensor_perm (triangle L) c).2]
  exact Prod.ext (same_gram cx tx c₂ t₂ c) (Prod.ext
    (same_gram cy ty (swap_inj c₃) (swap_inj t₃) c) (same_gram cz tz c₁ t₁ c))

theorem twin_cuts (c : ℝ) :
    Blind.cuts (incidence (coherent L) c) = Blind.cuts (incidence (triangle L) c) :=
  Blind.cuts_of_grams (twin_grams L c)

end
end Approx
