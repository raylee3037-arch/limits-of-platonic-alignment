import Dyadic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! An entropy threshold for arbitrary batches of active leaves.
Choose an arbitrary posterior on each leaf. No uniformity inside a
public cell or linearity of the sensor is assumed. -/
namespace Suspension
noncomputable section
open Finset Real
open scoped Classical
variable {G : Type} [Fintype G] {d k : ℕ}

theorem kernel_total (q : G → Bits d → ℝ) (m : Bits d) (x : G → Bits d) :
    testTotal q m x=∑ y : G → Bits d, (∏ g, q g (y g))*testKernel m x y := by
  unfold testTotal
  rw [product_expansion,sum_mul]
  apply sum_congr rfl
  intro y _
  unfold testKernel tensorSign
  ring

theorem joint_atom {q : G → Bits d → ℝ} (nn : ∀ g x, 0≤q g x)
    (prob : ∀ g, ∑ x, q g x=1) (S : Finset (Bits d))
    (gone : ∀ m, m∉S → ∃ g, signal (q g) m=0)
    (small : 2^k*S.card<2^d) (x : G → Bits d) :
    (∏ g, q g (x g)) * 2^(k+1)≤1 := by
  have cap (j) (l : j<k+1) : 2^j*S.card<2^d :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))) small
  obtain ⟨f,h,z⟩ := double_tests q prob S gone (k+1) cap
  have a := z x
  simp only [kernel_total] at a
  rw [sum_comm] at a
  simp only [←mul_sum] at a
  have b (y) : 0 ≤ (∏ g, q g (y g)) * (∑ i, testKernel (f i) x y) :=
    mul_nonneg (prod_nonneg fun _ _ => nn _ _) (h x y)
  have c := (single_le_sum (s:=univ) (fun y _ => b y) (mem_univ x)).trans a.le
  simpa [test_diagonal] using c

def shannonNats (q : Bits d → ℝ) := -∑ x, q x*log (q x)

theorem atom_entropy {q : Bits d → ℝ} (nn : ∀ x, 0≤q x) (prob : ∑ x, q x=1) :
    ∃ a : Bits d, 0<q a ∧ -log (q a) ≤ shannonNats q := by
  obtain ⟨a,_,h⟩ := exists_max_image univ q univ_nonempty
  have t : 0<q a := by
    by_contra! z
    have w := sum_nonpos (s:=univ) fun x hx => (h x hx).trans z
    linarith
  refine ⟨a,t,neg_le_neg ?_⟩
  have f (x) : q x*log (q x)≤q x*log (q a) := by
    rcases (nn x).eq_or_lt with e|e
    · rw [←e,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (log_le_log e (h x (mem_univ x))) e.le
  simpa only [←sum_mul,prob,one_mul] using sum_le_sum (s:=univ) fun x _ => f x

theorem integer_jump {q : G → Bits d → ℝ} (nn : ∀ g x, 0≤q g x)
    (prob : ∀ g, ∑ x, q g x=1) (S : Finset (Bits d))
    (gone : ∀ m, m∉S → ∃ g, signal (q g) m=0)
    (small : 2^k*S.card<2^d) :
    ((k:ℝ)+1)*log 2 ≤ ∑ g, shannonNats (q g) := by
  choose x hx h using fun g => atom_entropy (nn g) (prob g)
  have t := joint_atom nn prob S gone small x
  have p : 0 < ∏ g, q g (x g) := prod_pos fun _ _ => hx _
  have a := log_le_log (mul_pos p (pow_pos (by norm_num : (0:ℝ)<2) (k+1))) t
  rw [log_mul p.ne' (by positivity),log_prod (fun g _ => (hx g).ne'),log_pow,
    log_one,Nat.cast_add,Nat.cast_one] at a
  have u := sum_le_sum (s:=univ) fun g _ => h g
  rw [sum_neg_distrib] at u
  linarith
end
end Suspension
