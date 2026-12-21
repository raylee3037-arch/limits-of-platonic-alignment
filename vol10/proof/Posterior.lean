import Clock

/-! From all six uniform pair tables to an exact six-contrast expansion. -/
namespace Release
noncomputable section
open Finset

def expect (v : Word → ℝ) (f : Word → ℤ) : ℝ := ∑ x, v x * (f x : ℝ)
def PairFlat (v : Word → ℝ) (a b : Word → Digit) : Prop :=
  ∀ C : Digit → Digit → ℤ, expect v (fun y => C (a y) (b y)) =
    ((∑ i, ∑ j, C i j : ℤ) : ℝ) / 16
structure Flat (v : Word → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ v x
  one : ∑ x, v x = 1
  ab : PairFlat v z0 z1
  ac : PairFlat v z0 z2
  ad : PairFlat v z0 z3
  bc : PairFlat v z1 z2
  bd : PairFlat v z1 z3
  cd : PairFlat v z2 z3

set_option maxHeartbeats 1000000 in
theorem uniform_tests : ∀ a b : Digit,
    (∑ i, ∑ j : Digit, pairK (a-i) (b-j)) = 0 ∧
    (∑ i : Digit, ∑ _j : Digit, singleK (a-i)) = 0 ∧
    (∑ _i : Digit, ∑ j : Digit, singleK (b-j)) = 0 ∧
    (∑ i, ∑ j : Digit, singleK ((a-i)+(b-j))) = 0 := by decide

variable {v : Word → ℝ}
theorem vanish {f g : Word → Digit} (p : PairFlat v f g) (x : Word) :
    expect v (fun y => pairK (f x - f y) (g x - g y)) = 0 ∧
    expect v (fun y => singleK (f x - f y)) = 0 ∧
    expect v (fun y => singleK (g x - g y)) = 0 ∧
    expect v (fun y => singleK ((f x - f y)+(g x - g y))) = 0 := by
  obtain ⟨h1,h2,h3,h4⟩ := uniform_tests (f x) (g x)
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [h1, Int.cast_zero, zero_div] using
      p (fun i j => pairK (f x-i) (g x-j))
  · simpa only [h2, Int.cast_zero, zero_div] using
      p (fun i _ => singleK (f x-i))
  · simpa only [h3, Int.cast_zero, zero_div] using
      p (fun _ j => singleK (g x-j))
  · simpa only [h4, Int.cast_zero, zero_div] using
      p (fun i j => singleK ((f x-i)+(g x-j)))

theorem residual_zero (h : Flat v) (x : Word) :
    expect v (fun y => residual (x-y)) = 0 := by
  obtain ⟨ab,a,b,ab'⟩ := vanish h.ab x
  obtain ⟨ac,_,c,ac'⟩ := vanish h.ac x
  obtain ⟨ad,_,d,ad'⟩ := vanish h.ad x
  have bc := (vanish h.bc x).1
  have bd := (vanish h.bd x).1
  have cd := (vanish h.cd x).1
  unfold expect at *
  simp only [residual, z0_sub, z1, z2, z3, Prod.fst_sub, Prod.snd_sub,
    Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    mul_sub, mul_add, mul_left_comm _ (2:ℝ), sum_add_distrib, sum_sub_distrib,
    ← mul_sum] at *
  rw [ab,ac,ad,bc,bd,cd,a,b,c,d,ab',ac',ad']
  norm_num

def Expanded (v : Word → ℝ) (a b c d e f : ℝ) : Prop :=
  ∀ x, 64 * v x = 1 +
    (co (l1 x):ℝ)*a + (si (l1 x):ℝ)*b +
    (co (l2 x):ℝ)*c + (si (l2 x):ℝ)*d +
    (co (l3 x):ℝ)*e + (si (l3 x):ℝ)*f

theorem flat_expansion (h : Flat v) :
    ∃ a b c d e f, Expanded v a b c d e f := by
  refine ⟨2*expect v (fun y => co (l1 y)), 2*expect v (fun y => si (l1 y)),
    2*expect v (fun y => co (l2 y)), 2*expect v (fun y => si (l2 y)),
    2*expect v (fun y => co (l3 y)), 2*expect v (fun y => si (l3 y)), ?_⟩
  intro x
  have z := residual_zero h x
  have key (y : Word) : (if x=y then (64:ℝ) else 0) =
      1 + (residual (x-y) : ℝ) + 2*(dotTerms x y : ℝ) := by
    exact_mod_cast point_identity x y
  have T := sum_congr (s₁:=univ) rfl (fun y _ => congrArg (v y * ·) (key y))
  unfold expect at *
  simp only [dotTerms, Int.cast_add, Int.cast_mul, mul_ite, mul_zero,
    sum_ite_eq, mem_univ, ite_true, mul_add, mul_one, sum_add_distrib,h.one,z] at T
  simp only [mul_left_comm (v _) (2:ℝ),
    mul_left_comm (v _) (Int.cast _ : ℝ), ← mul_sum] at T
  linarith only [T]

theorem shift_cap (h : Flat v) (x : Word) : v x + v (shift x) = 1/32 := by
  obtain ⟨a,b,c,d,e,f,hv⟩ := flat_expansion h
  obtain ⟨h1,h2,h3,h4,h5,h6,_,_⟩ := flip_contrasts x
  have t := hv (shift x)
  rw [h1,h2,h3,h4,h5,h6] at t
  simp only [Int.cast_neg, neg_mul] at t
  linarith only [t,hv x]

theorem atom_cap (h : Flat v) (x : Word) : v x ≤ 1/32 := by
  linarith only [shift_cap h x,h.nonneg (shift x)]

end
end Release
