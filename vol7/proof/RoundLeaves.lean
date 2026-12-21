import BitJump

/-! Converting conditional prices to an integer allocation without
raising their expectation. The prices can include a different probe
depth at each leaf. -/
namespace Suspension
noncomputable section
open Finset Real
open scoped Classical
variable {G Y : Type} [Fintype G] [Fintype Y] {d k : ℕ}

theorem leaf_average [Nonempty Y] (q : G → Y → Bits d → ℝ) (w : G → Y → ℝ)
    (nn : ∀ g y x, 0≤q g y x) (prob : ∀ g y, ∑ x, q g y x=1)
    (mix : ∀ g, ∑ y, w g y=1) (pos : ∀ g y, 0≤w g y)
    (S : Finset (Bits d)) (gone : ∀ m, m∉S → ∃ g, ∀ y, signal (q g y) m=0)
    (small : 2^k*S.card<2^d) :
    ((k:ℝ)+1)*log 2 ≤ ∑ g, ∑ y, w g y*shannonNats (q g y) := by
  choose a _ least using fun g => exists_min_image univ
    (fun y => shannonNats (q g y)) univ_nonempty
  have t (m) (h : m∉S) : ∃ g, signal (q g (a g)) m=0 := by
    obtain ⟨g,hg⟩ := gone m h
    exact ⟨g,hg _⟩
  apply le_trans (integer_jump (fun g => nn g (a g)) (fun g => prob g (a g)) S t small)
  apply sum_le_sum
  intro g _
  have z := sum_le_sum (s:=univ) fun y hy =>
    mul_le_mul_of_nonneg_left (least g y hy) (pos g y)
  rwa [←sum_mul,mix,one_mul] at z

theorem leaf_tail (S : Finset (Bits d)) (zero : flatWord d∈S)
    (gap : 2^k*S.card<2^d → False) : 2^(d-k)≤S.card := by
  by_cases h : k≤d
  · apply Nat.le_of_mul_le_mul_left _ (show 0<(2:ℕ)^k by positivity)
    rw [←pow_add,Nat.add_sub_of_le h]
    exact not_lt.mp gap
  rw [Nat.sub_eq_zero_of_le (by omega : d≤k),pow_zero]
  exact card_pos.mpr ⟨_,zero⟩

theorem integral_increment {a b n u : ℕ} {x y : ℝ}
    (lo : (a:ℝ)≤y-x) (hi : y-x≤b)
    (fx : (n:ℝ)≤x) (gx : x<(n:ℝ)+1)
    (fy : (u:ℝ)≤y) (gy : y<(u:ℝ)+1) :
    a≤u-n ∧ u-n≤b := by
  have m : n+a<u+1 := by exact_mod_cast (show (n:ℝ)+a < u+1 by linarith)
  have q : u<n+b+1 := by exact_mod_cast (show (u:ℝ)<n+b+1 by linarith)
  omega

theorem shrinking_tail {a d n : ℕ} (one : 1≤a) :
    2*((2:ℝ)^(d-(n+a))-1)≤2^(d-n)-1 := by
  by_cases h : d≤n+a
  · rw [Nat.sub_eq_zero_of_le h,pow_zero]
    linarith [one_le_pow₀ (show (1:ℝ)≤2 by norm_num) (n:=d-n)]
  have u : (2:ℝ)^(d-(n+a)+1)≤2^(d-n) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_succ] at u
  linarith

theorem round_leaves (T R P f : ℕ → ℝ) (t : ℕ)
    (start : T 0=R 0) (stop : T t=R t)
    (tail : ∀ i≤t, R i≤T i) (round : ∀ i≤t, 0≤f i) (init : f 0=0)
    (cost : ∀ i<t, P i≤P (i+1))
    (mass : ∀ i<t, R (i+1)-R (i+2)≤R i-R (i+1)) (endmass : R t=R (t+1)) :
    (∑ i ∈ range t, (R i-R (i+1))*(P i+f i-f (i+1))) ≤
    ∑ i ∈ range t, (T i-T (i+1))*P i := by
  let V := fun i => (T i-R i)*P i-(R i-R (i+1))*f i
  have h (i : ℕ) (hi : i∈range t) :
      (R i-R (i+1))*(P i+f i-f (i+1)) ≤ (T i-T (i+1))*P i + (V (i+1)-V i) := by
    have q := mem_range.mp hi
    have a := sub_nonneg.mpr (tail (i+1) q)
    have b := round (i+1) q
    unfold V
    linear_combination (T (i+1)-R (i+1)) * cost i q + (f (i+1)) * mass i q
  have s := sum_le_sum h
  rw [sum_add_distrib,sum_range_sub] at s
  simpa [V,start,stop,endmass,init] using s
end
end Suspension
