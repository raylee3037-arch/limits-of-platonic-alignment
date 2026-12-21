import Serial
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Pricing an extra public copy versus breaking the link. The normalized
capacity x is the total number of slots divided by the row count. -/
namespace Suspension
noncomputable section
open Finset Real

theorem extra_copy_count {X : Type} [Fintype X] (c : X → ℕ)
    (live : ∀ x, 1≤c x) (T : ℕ) (limit : ∑ i, c i ≤ T) :
    Fintype.card X + (univ.filter fun i => 2 ≤ c i).card ≤ T := by
  have l (x : X) : 1+(if 2≤c x then 1 else 0) ≤ c x := by
    split_ifs <;> have := live x <;> omega
  have h := (sum_le_sum (s:=univ) fun x _ => l x).trans limit
  simpa [sum_add_distrib] using h

theorem endpoint_choice {x h a w : ℝ} (ha : 0≤a) (hw : 0≤w)
    (live : 1≤x) (forced : 2-x ≤ h) (entropy : 1/3≤h) :
    min w (a*log (5/3)+w/3) ≤ a*log x+w*h := by
  rcases le_total (5/3) x with big|small
  · have m := mul_le_mul_of_nonneg_left (log_le_log (by norm_num) big) ha
    apply (min_le_right _ _).trans
    linarith [mul_le_mul_of_nonneg_left entropy hw]
  let s := 3*(x-1)/2
  have lo : 0≤s := by unfold s;linarith
  have hi : 0≤1-s := by unfold s;linarith
  have e : (1-s)*1+s*(5/3)=x := by unfold s;ring
  have b := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (5/3:ℝ) ∈ Set.Ioi 0 by norm_num) hi lo (by ring)
  simp only [smul_eq_mul,e,log_one,mul_zero,zero_add] at b
  have k : 1-s+s/3 ≤ h := by unfold s;linarith
  have c : (1-s)*w+s*(a*log (5/3)+w/3) ≤ a*log x+w*h := by
    linarith [mul_le_mul_of_nonneg_left b ha,mul_le_mul_of_nonneg_left k hw]
  have p := mul_le_mul_of_nonneg_left (min_le_left w (a*log (5/3)+w/3)) hi
  have q := mul_le_mul_of_nonneg_left (min_le_right w (a*log (5/3)+w/3)) lo
  linarith

theorem finite_margin {D τ : ℝ} (large : 1<D)
    (one : 1/2 ≤ τ+(1-τ)/D) :
    1/2-τ ≤ 1/(2*(D-1)) := by
  rw [le_div_iff₀ (by linarith : 0<2*(D-1))]
  have h : (1/2-τ)*D ≤ 1-τ :=
    (le_div_iff₀ (by linarith : 0<D)).mp (by linarith)
  linarith

theorem overlapping_blocks {v : ℕ → ℝ} {a b : ℝ} (base : 0≤v 0)
    (step : ∀ n, v n+a ≤ v (n+1)+b) (n : ℕ) :
    (n:ℝ)*(a-b) ≤ v n := by
  induction n with
  | zero => simpa using base
  | succ k ih =>
    push_cast
    linarith [step k]

theorem slot_threshold {τ b c h : ℝ} (l : 0<b)
    (depth : b*h < 1-b*τ) (cap : c≤τ+h) :
    c < 1/b := by
  rw [lt_div_iff₀ l]
  linarith [mul_le_mul_of_nonneg_left cap l.le]

theorem reset_price {v τ : ℝ} (hv : 0≤v) (high : v≤1/5)
    (lo : 2/5≤τ) (hi : τ<1/2) :
    let A := (1+v^2)/2
    let p := (A-τ)/(A*(1-A))
    0 < p ∧ p<1 ∧ (1-p)*A+p*A^2=τ := by
  let A := (1+v^2)/2
  have al : 1/2≤A := by unfold A;nlinarith
  have ah : A≤13/25 := by unfold A;nlinarith
  have hp : 0 < A*(1-A) := mul_pos (by linarith) (by linarith)
  refine ⟨div_pos (by linarith : 0<A-τ) hp, (div_lt_one hp).mpr ?_,?_⟩
  · nlinarith
  · change (1-(A-τ)/(A*(1-A)))*A+(A-τ)/(A*(1-A))*A^2=τ
    linear_combination -1 * (div_mul_cancel₀ (A-τ) hp.ne')

end
end Suspension
