import Characters

/-! A product inequality coupling the unseen posterior choices of all
probe leaves. The choices are independent copies for the proof only. -/
namespace Suspension
noncomputable section
open Finset
open scoped Classical
variable {d : ℕ} {G : Type} [Fintype G]

theorem cross_cancel (x y : G → Bits d) (a b : ℝ) :
    (∑ m, (a * ∏ g, contrast m (x g)) * (b * ∏ g, contrast m (y g))) =
       a*b*∑ m, ∏ g, contrast m (x g)*contrast m (y g) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro m _
  rw [prod_mul_distrib]
  ring

theorem diagonal_bound (p : G → Bits d → ℝ) (nn : ∀ g x, 0≤p g x) :
    (2:ℝ)^d * (∏ g, ∑ u, (p g u)^2) ≤ ∑ m : Bits d, ∏ g, (signal (p g) m)^2 := by
  let w := fun x : G → Bits d => ∏ g, p g (x g)
  have hw (x) : 0≤w x := prod_nonneg fun g _ => nn g _
  let t := fun m (x : G → Bits d) => w x * ∏ g, contrast m (x g)
  have ex (m : Bits d) : (∏ g, (signal (p g) m)^2) =
      ∑ x, ∑ y, t m x * t m y := by
    rw [prod_pow,product_expansion,sq]
    simp only [t,w,sum_mul,mul_sum]
    rw [sum_comm]
  have h (x : G → Bits d) : (2:ℝ)^d * (∏ g, (p g (x g))^2) ≤
      ∑ y, ∑ m, t m x*t m y := by
    have pos (y) : 0≤∑ m, t m x*t m y := by
      unfold t
      rw [cross_cancel]
      exact mul_nonneg (mul_nonneg (hw x) (hw y)) (characters_nonneg x y)
    apply le_trans _ (single_le_sum (s:=univ) (fun y _ => pos y) (mem_univ x))
    unfold t
    rw [cross_cancel,characters_same,prod_pow]
    unfold w
    exact le_of_eq (by ring)
  rw [Fintype.prod_sum (fun g x => (p g x)^2),mul_sum]
  simp_rw [ex]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm]
  exact h x

theorem across_groups (a : G → ℝ) (h : ∀ g, 0≤a g) (t : ∀ g, a g≤1)
    (z : G) : (∏ g, a g)≤a z := by
  have q : (∏ g ∈ univ.erase z, a g)≤1 := prod_le_one₀ (fun g _ => h g) (fun g _ => t g)
  rw [←mul_prod_erase univ a (mem_univ z)]
  simpa using mul_le_mul_of_nonneg_left q (h z)

theorem tuple_collision {p : G → Bits d → ℝ} {b : ℕ}
    (nn : ∀ g x, 0≤p g x) (total : ∀ g, ∑ x, p g x=1) (few : ∀ g, Few (p g) b)
    (choose : Bits d → G) :
    (2:ℝ)^d ≤ (b:ℝ)^Fintype.card G * (∑ m, (signal (p (choose m)) m)^2) := by
  have head : 1 ≤ (b:ℝ)^Fintype.card G * (∏ g, ∑ x, (p g x)^2) := by
    have h := one_le_prod₀ (s:=univ) (fun g _ => collision_cost (total g) (few g))
    simpa [prod_mul_distrib] using h
  have h (m : Bits d) : (∏ g, (signal (p g) m)^2)≤(signal (p (choose m)) m)^2 :=
    across_groups _ (fun g => sq_nonneg _) (fun g => signal_cap (nn g) (total g) m) (choose m)
  have w := (diagonal_bound p nn).trans (sum_le_sum (s:=univ) fun m _ => h m)
  calc
    _ = (2:ℝ)^d*1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left head (by positivity)
    _ = (b:ℝ)^Fintype.card G * ((2:ℝ)^d * (∏ g, ∑ x, (p g x)^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left w (by positivity)
end
end Suspension
