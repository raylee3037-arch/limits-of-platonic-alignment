import Full

/-! A joint test on six pair marginals. Its sum is exactly 48 on
two distinguished words and zero everywhere else in the cyclic world. -/
namespace Relations
open Finset
def price2 (a b : Fin 4) : ℤ :=
  if a=b then (if a.val<2 then 8 else 0)
  else if a.val<2 ∧ b.val<2 then -4
  else if a.val≥2 ∧ b.val≥2 then 0
  else if a.val%2=b.val%2 then -2 else 1
def price6 (a b c d : Fin 4) := price2 a b+price2 a c+price2 a d+
    price2 b c+price2 b d+price2 c d

theorem total_price2 : ∑ a, ∑ b, price2 a b=4 := by decide
set_option maxHeartbeats 1000000 in
theorem two_special : ∀ a b c d : Fin 4, a+b+c+d=0 →
    price6 a b c d=if (a=b ∧ b=c ∧ c=d ∧ a.val<2) then 48 else 0 := by decide

noncomputable section
variable {X : Type} [Fintype X] {p : X → ℝ} {w : Fin 4 → X → Fin 4}

def pairMean (p : X → ℝ) (w : Fin 4 → X → Fin 4) :=
  ∀ i j, i≠j → ∀ f : Fin 4 → Fin 4 → ℝ,
    ∑ x, p x*f (w i x) (w j x) = (∑ a, ∑ b, f a b)/16

def pairTest (p : X → ℝ) (w : Fin 4 → X → Fin 4) (x : X) (i j : Fin 4) :=
  ∑ t, p t*(price2 (w i t-w i x) (w j t-w j x):ℝ)

theorem displaced (cap : pairMean p w) (x : X) {i j : Fin 4} (ne : i≠j) :
    pairTest p w x i j=1/4 := by
  let k (a b : Fin 4) := (price2 a b:ℝ)
  have row (a : Fin 4) : ∑ b, k (a-w i x) (b-w j x)=∑ b, k (a-w i x) b :=
    Equiv.sum_comp (Equiv.subRight (w j x)) (k (a-w i x))
  have col : ∑ a, ∑ b, k (a-w i x) b=∑ a, ∑ b, k a b :=
    Equiv.sum_comp (Equiv.subRight (w i x)) (fun a => ∑ b, k a b)
  have e := cap i j ne (fun a b => k (a-w i x) (b-w j x))
  simp only [row,col] at e
  simp only [k,← Int.cast_sum,total_price2] at e
  unfold pairTest
  rw [e]
  norm_num

theorem bank_atom (cap : pairMean p w) (nn : ∀ x,0 ≤ p x)
    (ok : ∀ t,w 0 t+w 1 t+w 2 t+w 3 t=0) (x : X) : p x ≤ 1/32 := by
  let z (i : Fin 4) (t : X) := w i t-w i x
  let v (t : X) := (price6 (z 0 t) (z 1 t) (z 2 t) (z 3 t):ℝ)
  have live (t) : z 0 t+z 1 t+z 2 t+z 3 t=0 := by
    unfold z
    rw [sub_add_sub_comm,sub_add_sub_comm,sub_add_sub_comm,ok,ok,sub_self]
  have good (t) : 0≤p t*v t := by
    refine mul_nonneg (nn _) ?_
    unfold v
    rw [two_special _ _ _ _ (live t)]
    split <;> norm_num
  have hx : v x=48 := by
    unfold v
    rw [two_special _ _ _ _ (live x)]
    simp [z]
  have s : ∑ t, p t*v t=6*(1/4) := by
    have a : ∑ t, p t*v t=pairTest p w x 0 1 + pairTest p w x 0 2 + pairTest p w x 0 3+
        pairTest p w x 1 2 + pairTest p w x 1 3 + pairTest p w x 2 3 := by
      simp only [v,z,price6,Int.cast_add,mul_add,sum_add_distrib,pairTest]
    rw [a,displaced cap x (by decide : (0 : Fin 4)≠1),
      displaced cap x (by decide : (0 : Fin 4)≠2),displaced cap x (by decide : (0 : Fin 4)≠3),
      displaced cap x (by decide : (1 : Fin 4)≠2),displaced cap x (by decide : (1 : Fin 4)≠3),
      displaced cap x (by decide : (2 : Fin 4)≠3)]
    norm_num
  have h := single_le_sum (f:=fun t => p t*v t) (fun t _ => good t) (mem_univ x)
  rw [s,hx] at h
  linarith

open scoped Classical
theorem bank_size (cap : pairMean p w) (nn : ∀ x,0 ≤ p x) (one : ∑ x, p x=1)
    (ok : ∀ t,w 0 t+w 1 t+w 2 t+w 3 t=0) :
    32 ≤ (univ.filter (fun x => 0<p x)).card := by
  classical
  let S := univ.filter (fun x => 0<p x)
  have t : ∑ x ∈ S, p x=1 := by
    rw [← one]
    apply sum_subset (subset_univ _)
    intro x hx h
    exact le_antisymm (le_of_not_gt (fun hh => h (mem_filter.mpr ⟨hx,hh⟩))) (nn _)
  have d := sum_le_sum (s:=S) (fun x _ => bank_atom cap nn ok x)
  rw [t,sum_const,nsmul_eq_mul] at d
  have q : (32:ℝ) ≤ S.card := by linarith
  exact_mod_cast q

end
end Relations
