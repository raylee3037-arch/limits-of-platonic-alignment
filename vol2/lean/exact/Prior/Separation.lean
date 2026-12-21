import Four
import Planar

/-! Quantifiers of the diagnostic impossibility, and conversion to binary logs. -/
namespace Blind
noncomputable section
open Finset Real

variable {I : Type} [Fintype I]

/-- Mutual information in bits from unnormalized nonnegative masses of positive
total mass. Mathlib's totalized log implements zero-mass summands. -/
def mi (p : Sq I) : ℝ :=
  let W := ∑ i, ∑ j, p i j
  ∑ i, ∑ j, p i j / W * (log ((p i j * W) / ((∑ k, p i k) * (∑ l, p l j))) / log 2)

theorem no_info (g : I → ℝ) : mi (fun i _ => g i) = 0 := by
  unfold mi
  dsimp
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  have e : g i * (∑ a, ∑ _b : I, g a) = (∑ _k : I, g i) * (∑ l, g l) := by
    simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
    ring
  rw [e]
  by_cases h : (∑ _k : I, g i) * (∑ l, g l) = 0
  · rw [h]; simp
  · rw [div_self h]; simp

def info (T : Tri I) := (mi (ab T),mi (ac T),mi (bc T))

def Exact (T : Tri I) (n : ℕ) : Prop := Gets T (Fin n) ∧ ∀ m, Gets T (Fin m) → m ≤ n
def Exact4 (W : Quad I) (n : ℕ) : Prop := Gets4 W (Fin n) ∧ ∀ m, Gets4 W (Fin m) → m ≤ n

theorem two_errors (x y a b : ℝ) (h : x = y) :
    (a-b)/2 ≤ max |x-a| |y-b| := by
  subst y
  have u := (neg_le_abs (x-a)).trans (le_max_left |x-a| |x-b|)
  have v := (le_abs_self (x-b)).trans (le_max_right |x-a| |x-b|)
  linarith

variable [DecidableEq I] {z : I} {B C : Sq I}

theorem all_zero (p : Pair z B C) :
    info (both B C (heavy z)) = (0,0,0) ∧ info (both B C (cw z)) = (0,0,0) := by
  have first : ab (both B C (cw z)) = fun i _ => Fintype.card I * wt z i ^ 2 := by
    funext i j
    simp only [ab,cw_entry p,line_sum p]
  have other : ac (both B C (heavy z)) = fun i _ => Fintype.card I * wt z i ^ 2 := by
    funext i k
    simp only [ac,heavy_entry,mul_pow,p.left.sign,p.right.sign,
      mul_one,sum_const,card_univ,nsmul_eq_mul]
  have last : bc (both B C (cw z)) = fun _ _ => 3 * ((Fintype.card I : ℝ)-1) := by
    funext j k; exact last_pair p j k
  have last' : bc (both B C (heavy z)) = bc (both B C (cw z)) := by
    funext j k; rw [last_pair p,heavy_last p]
  simp only [info, ← (first_pairs p).1, (first_pairs p).2, last', first,other,last,
    no_info,and_self]

theorem three_site (p : Pair z B C) (hd : 4 ≤ Fintype.card I) :
    let T := both B C (heavy z)
    let V := both B C (cw z)
    grams T = grams V ∧ observations T = observations V ∧ info T = (0,0,0) ∧
    info V = (0,0,0) ∧ Exact T (Fintype.card I) ∧ Exact V 3 := by
  have hg := swap_grams (mix_grams p.left.cols (swap_grams
    (mix_grams p.right.cols (equal_grams z))))
  have e := (Fintype.equivFin I).symm.toEmbedding
  refine ⟨hg,indistinguishable p,(all_zero p).1,(all_zero p).2,
    ⟨?_,fun m h => by simpa using capacity h⟩,?_,?_⟩
  · exact restrict_gets ((both_gets p.left.cols p.right.cols _ _).mpr
      (heavy_gets z (by omega))) e
  · exact (both_gets p.left.cols p.right.cols _ _).mpr (cw_three z hd)
  · exact fun m h => cw_bound z m ((both_gets p.left.cols p.right.cols _ _).mp h)

theorem four_site (p : Pair z B C) (hd : 4 ≤ Fintype.card I) :
    let T := lift4 (both B C (heavy z))
    let V := lift4 (both B C (cw z))
    fourCuts T = fourCuts V ∧ fourPairs T = fourPairs V ∧
    Exact4 T (Fintype.card I) ∧ Exact4 V 3 := by
  obtain ⟨h₁,h₂,_,h₃,_⟩ := four_result p hd
  obtain ⟨_,_,_,_,e,f⟩ := three_site p hd
  exact ⟨h₁,h₂,⟨extend_gets e.1 (Fintype.equivFin I).symm.toEmbedding,
    fun m h => e.2 m (merge_back h)⟩,h₃,fun m h => f.2 m (merge_back h)⟩

/-- Deterministic scalar predictors that factor through the observation. -/
theorem readout_floor (p : Pair z B C) (hd : 4 ≤ Fintype.card I)
    (r : Tri I → ℝ) (hr : ∀ X Y, observations X = observations Y → r X = r Y) :
    let T := both B C (heavy z)
    let V := both B C (cw z)
    Exact T (Fintype.card I) ∧ Exact V 3 ∧
    ((Fintype.card I : ℝ)-3)/2 ≤ max |r T - Fintype.card I| |r V - 3| := by
  obtain ⟨_,h,_,_,e,f⟩ := three_site p hd
  exact ⟨e,f,two_errors _ _ _ _ (hr _ _ h)⟩

def price (x : ℝ) := 3 * log x / (2 * log 2)
def gap (d : ℝ) := log (d^3 / (27*(d-1)^2)) / (2 * log 2)

theorem gap_bound (d b : ℝ) (hd : 25 ≤ d) (hb : 0 < b) (hu : b^3 ≤ 27*(d-1)^2) :
    0 < gap d ∧ gap d ≤ price d - price b := by
  have hd0 : 0 < d := by linarith
  have h' : 0 < d-1 := by linarith
  have hL : 0 < log 2 := log_pos (by norm_num)
  have hM : 0 < 27*(d-1)^2 := by positivity
  have hl := log_le_log (pow_pos hb 3) hu
  rw [log_pow] at hl
  norm_num at hl
  unfold gap price
  constructor
  · exact div_pos (log_pos ((one_lt_div hM).mpr (strict_threshold _ hd))) (by positivity)
  · rw [← sub_div,log_div (by positivity) hM.ne',log_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    norm_num
    linarith

theorem planar_readout (p : Pair z B C) (hd : 25 ≤ Fintype.card I)
    (S : Set (Point z)) (hne : S.Nonempty) (a b : ℝ)
    (ha : IsLUB ((fun q => q.val (both B C (heavy z))) '' S) a)
    (hb : IsLUB ((fun q => q.val (both B C (cw z))) '' S) b) (hb0 : 0 < b)
    (r : Tri I → ℝ) (hr : ∀ X Y, observations X = observations Y → r X = r Y) :
    let T := both B C (heavy z)
    let V := both B C (cw z)
    0 < gap (Fintype.card I) ∧ gap (Fintype.card I) ≤ price a - price b ∧
    gap (Fintype.card I)/2 ≤ max |r T - price a| |r V - price b| := by
  obtain ⟨he,hu,_⟩ := envelope_gap p hd S hne a b ha hb
  subst a
  obtain ⟨hp,hl⟩ := gap_bound _ b (by exact_mod_cast hd) hb0 hu
  exact ⟨hp,hl,(div_le_div_of_nonneg_right hl (by norm_num : (0:ℝ) ≤ 2)).trans
    (two_errors _ _ _ _ (hr _ _ (indistinguishable p)))⟩

end
end Blind
