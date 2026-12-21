import Information

/-! Integer certificate for the cyclic four-coordinate law. The correction
to 24 I is an explicit sum of real squares. All finite tests use kernel
reduction of decidable propositions. -/
namespace Recall
open Finset
abbrev Pair4 := Fin 4 × Fin 4

def costEntry (a b : Fin 4) : ℤ :=
  if a=b then (if a.val<2 then 8 else 0)
  else if a.val<2 ∧ b.val<2 then -4
  else if a.val≥2 ∧ b.val≥2 then 0
  else if a.val%2=b.val%2 then -2 else 1

def kernel (x : Pair4) : ℤ :=
  costEntry x.1 x.2 + costEntry (-x.1) (-x.2)

def six (a b c d : Fin 4) : ℤ :=
  kernel (a,b) + kernel (a,c) + kernel (a,d) +
  kernel (b,c) + kernel (b,d) + kernel (c,d)

def freq (a b : Fin 4) : ℤ :=
  if a=0 ∧ b=0 then 4
  else if a=0 then (if b=2 then 0 else 4)
  else if b=0 then (if a=2 then 0 else 4)
  else if a=2 ∨ b=2 then 12
  else if a=b then 0 else 24

def gap (u : Pair4) : ℤ := 24 - freq u.1 u.2
def dot4 (u x : Pair4) := u.1*x.1 + u.2*x.2
def c4 (u x : Pair4) : ℤ :=
  if dot4 u x = 0 then 1 else if dot4 u x = 2 then -1 else 0
def s4 (u x : Pair4) : ℤ :=
  if dot4 u x = 1 then 1 else if dot4 u x = 3 then -1 else 0

set_option maxHeartbeats 1800000 in
theorem group_witness : ∀ a b c d : Fin 4, a+b+c+d=0 →
    (if a=0 ∧ b=0 ∧ c=0 ∧ d=0 then (96:ℤ) else 0) ≤ six a b c d := by decide

theorem gap_pos : ∀ u : Pair4, 0 ≤ gap u := by decide
theorem gap_origin : gap (0,0) = 20 := by decide

set_option maxHeartbeats 3000000 in
theorem four_phase : ∀ i j k l : Fin 4,
    (if i-j-k+l=0 then (1:ℤ) else if i-j-k+l=2 then -1 else 0) =
    (if i-j=0 then 1 else if i-j=2 then -1 else 0) *
    (if k-l=0 then 1 else if k-l=2 then -1 else 0) +
    (if i-j=1 then 1 else if i-j=3 then -1 else 0) *
    (if k-l=1 then 1 else if k-l=3 then -1 else 0) := by decide

theorem phase_inner (u x y : Pair4) :
    c4 u (x-y) = c4 u x*c4 u y + s4 u x*s4 u y := by
  have e : dot4 u (x-y) = dot4 u x - dot4 u y := by
    simp only [dot4, Prod.fst_sub, Prod.snd_sub, mul_sub, sub_add_sub_comm]
  unfold c4 s4
  rw [e]
  simpa only [sub_zero,add_zero] using four_phase (dot4 u x) 0 (dot4 u y) 0

set_option maxHeartbeats 4000000 in
theorem group_spectrum : ∀ z : Pair4,
    8 * kernel z = (if z=0 then (384:ℤ) else 0) -
    ∑ u : Pair4, gap u * c4 u z := by decide

noncomputable section
def score (v : Pair4 → ℝ) : ℝ :=
  ∑ x, ∑ y, v x * v y * (kernel (x-y) : ℝ)

def energy4 (v : Pair4 → ℝ) (u : Pair4) :=
  (∑ x, v x*(c4 u x:ℝ))^2 + (∑ x, v x*(s4 u x:ℝ))^2

theorem correction (v : Pair4 → ℝ) (u : Pair4) :
    (∑ x, ∑ y, v x * v y * ((gap u:ℝ) * (c4 u (x-y):ℝ))) =
    (gap u:ℝ) * energy4 v u := by
  simp only [phase_inner, Int.cast_add, Int.cast_mul, energy4, sq, sum_mul_sum]
  simp only [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem total_correction (v : Pair4 → ℝ) :
    8 * score v = 384 * coll v - ∑ u : Pair4, (gap u:ℝ) * energy4 v u := by
  have entry (x y : Pair4) :
      8 * (kernel (x-y):ℝ) = (if x=y then (384:ℝ) else 0) -
      ∑ u, (gap u:ℝ)*(c4 u (x-y):ℝ) := by
    have h := congrArg Int.cast (α := ℤ) (β := ℝ) (group_spectrum (x-y))
    simpa only [Int.cast_mul,Int.cast_sum,Int.cast_sub,Int.cast_ofNat,Int.cast_zero,
      apply_ite (Int.cast (R:=ℝ)),sub_eq_zero] using h
  have row (x y : Pair4) : 8 * (v x * v y * (kernel (x-y):ℝ)) =
      (if x=y then 384 * (v x)^2 else 0) -
      ∑ u, v x * v y * ((gap u:ℝ)*(c4 u (x-y):ℝ)) := by
    rw [← mul_sum, ← mul_assoc, mul_comm 8, mul_assoc, entry, mul_sub]
    split
    · next h => subst y; ring
    · ring
  unfold score
  simp only [mul_sum, row, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
  rw [← mul_sum]
  congr 1
  simp_rw [← correction]
  rw [sum_comm (f:=fun u x => ∑ y, v x * v y * ((gap u:ℝ) * (c4 u (x-y):ℝ)))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

theorem pair_spectral_bound (v : Pair4 → ℝ) (norm : ∑ x, v x=1) :
    8 * score v ≤ 384 * coll v - 20 := by
  rw [total_correction]
  have pos (u : Pair4) : 0 ≤ (gap u:ℝ)*energy4 v u := by
    have g : 0 ≤ (gap u:ℝ) := by exact_mod_cast gap_pos u
    unfold energy4; positivity
  have h := single_le_sum (f:=fun u => (gap u:ℝ)*energy4 v u)
    (fun u _ => pos u) (mem_univ (0,0))
  have z : energy4 v (0,0) = 1 := by simp [energy4,c4,s4,dot4,norm]
  rw [z,gap_origin] at h
  norm_num at h
  linarith

end
end Recall
