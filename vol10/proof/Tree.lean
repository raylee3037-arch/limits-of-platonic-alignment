import Information
import Mathlib.Algebra.BigOperators.Fin

/-! A canonical response tree with n remaining observations has 32^n+20*u leaves.
Its reward r is the expected number of early actions times 32^n. -/
namespace Release
noncomputable section
open Finset

inductive Can : ℕ → ℕ → ℝ → Prop
  | stop : Can 0 0 0
  | wait {n : ℕ} {u : Fin 32 → ℕ} {r : Fin 32 → ℝ} :
      (∀ i, Can n (u i) (r i)) → Can (n+1) (∑ i, u i) (∑ i, r i)
  | act {n : ℕ} {u : Fin 12 → ℕ} {r : Fin 12 → ℝ}
      {v : Fin 40 → ℕ} {s : Fin 40 → ℝ} :
      (∀ i, Can n (u i) (r i)) → (∀ j, Can n (v j) (s j)) →
      Can (n+1) (32^n + ∑ i, u i + ∑ j, v j) (32^(n+1) + ∑ i, r i + (∑ j, s j)/2)

def units : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _+1, 0 => 0
  | n+1, k+1 => 32^n + 12*units n (k+1) + 40*units n k

def price (n k u : ℕ) (r : ℝ) : ℝ := 32^n + 20*u - 2^k * (5/8) * r

def floorCost : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n+1, 0 => 32^(n+1)
  | n+1, k+1 => 12*floorCost n (k+1) + 40*floorCost n k - 20*2^(k+1)*32^n

theorem no_reward_loss {n u r} (h : Can n u r) : 0 ≤ r := by
  induction h with
  | stop => exact le_rfl
  | wait _ ih => exact sum_nonneg fun i _ => ih i
  | act _ _ ih ik =>
    exact add_nonneg (add_nonneg (by positivity) (sum_nonneg fun i _ => ih i))
      (div_nonneg (sum_nonneg fun j _ => ik j) (by norm_num))

theorem no_action (n : ℕ) : Can n 0 0 := by
  induction n with
  | zero => exact .stop
  | succ n ih =>
    simpa using Can.wait (u:=fun _ => 0) (r:=fun _ => 0) (fun _ => ih)

theorem zero_units (n : ℕ) : units n 0 = 0 := by cases n <;> simp [units]
theorem free_floor (n : ℕ) : floorCost n 0 = 32^n := by cases n <;> simp [floorCost]

theorem wait_floor (n k : ℕ) : floorCost (n+1) k ≤ 32 * floorCost n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => norm_num [floorCost]
    | succ k =>
      have p : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
      simp only [floorCost, pow_zero, pow_succ]
      linarith
  | succ n ih =>
    cases k with
    | zero => simp only [free_floor, pow_succ]; exact le_of_eq (mul_comm _ _)
    | succ k =>
      have h := ih (k+1)
      simp only [floorCost] at h
      simp only [floorCost, pow_succ] at *
      linarith only [h,ih k]

theorem wait_price {n k d : ℕ} (u : Fin d → ℕ) (r : Fin d → ℝ) :
    ∑ i, price n k (u i) (r i) =
      d * (32:ℝ)^n + 20*(∑ i, u i : ℕ) - 2^k * (5/8) * (∑ i, r i) := by
  simp only [price,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,← mul_sum,Nat.cast_sum]

theorem act_price (n k : ℕ) (u : Fin 12 → ℕ) (r : Fin 12 → ℝ)
    (v : Fin 40 → ℕ) (s : Fin 40 → ℝ) :
    price (n+1) (k+1) (32^n + ∑ i, u i + ∑ j, v j)
      (32^(n+1) + ∑ i, r i + (∑ j, s j)/2) =
    (∑ i, price n (k+1) (u i) (r i)) + (∑ j, price n k (v j) (s j))
      - 20 * 2^(k+1)*32^n := by
  rw [wait_price,wait_price]
  simp only [price,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  ring

theorem act_base_price (n : ℕ) (u : Fin 12 → ℕ) (r : Fin 12 → ℝ)
    (v : Fin 40 → ℕ) (s : Fin 40 → ℝ) :
    price (n+1) 0 (32^n + ∑ i, u i + ∑ j, v j)
      (32^(n+1) + ∑ i, r i + (∑ j, s j)/2) =
    (∑ i, price n 0 (u i) (r i)) + (∑ j, price n 0 (v j) (s j))
      - 20 * 32^n + 5/16 * (∑ j, s j) := by
  rw [wait_price,wait_price]
  simp only [price,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,pow_zero,pow_succ]
  ring

theorem floor_add {d : ℕ} {x : Fin d → ℝ} {y : ℝ}
    (h : ∀ i, y ≤ x i) : d*y ≤ ∑ i, x i := by
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun i _ => h i)

theorem tree_bound {n u r} (h : Can n u r) (k : ℕ) :
    floorCost n k ≤ price n k u r := by
  induction h generalizing k with
  | stop => simp [price,floorCost]
  | @wait n u r _ ih =>
    have H := floor_add (fun i => ih i k)
    rw [wait_price] at H
    simp only [Nat.cast_ofNat] at H
    unfold price
    rw [pow_succ (32:ℝ),mul_comm ((32:ℝ)^n)]
    exact (wait_floor n k).trans H
  | @act n u r v s _ g ih jh =>
    cases k with
    | zero =>
      rw [act_base_price, free_floor, pow_succ]
      have H := floor_add (fun i => ih i 0)
      have J := floor_add (fun j => jh j 0)
      have q : 0 ≤ ∑ j, s j := sum_nonneg (fun j _ => no_reward_loss (g j))
      simp only [Nat.cast_ofNat,free_floor] at H J
      linarith
    | succ k =>
      rw [act_price, floorCost]
      have H := floor_add (fun i => ih i (k+1))
      have J := floor_add (fun j => jh j k)
      simp only [Nat.cast_ofNat] at H J
      linarith

end
end Release
