import Bit
import WhiteEnergy

/-! Directional price of a private refinement. Use the entries of the
posterior cue-future table for the coordinates J. -/
namespace Recall
noncomputable section
open Finset Real
variable {Y S J I : Type} [Fintype Y] [Fintype S] [Fintype J] [Fintype I]

theorem variance_pair (p r : S → ℝ) (unit : ∑ i, p i = 1) :
    (∑ i, ∑ j, p i*p j*(r i-r j)^2) =
    2*((∑ i, p i*(r i)^2) - (∑ i, p i*r i)^2) := by
  have e (i j : S) : p i*p j*(r i-r j)^2 =
      (p i*(r i)^2)*p j + p i*(p j*(r j)^2) - (2*p i*r i)*(p j*r j) := by ring
  simp only [e, mul_assoc 2 (p _), ← mul_sum, sum_sub_distrib, sum_add_distrib,
    ← sum_mul,unit,mul_one,one_mul]
  ring

def cellGain (p : S → ℝ) (r : S → J → ℝ) :=
    (∑ i, p i * ∑ t, (r i t)^2) - ∑ t, (∑ i, p i * r i t)^2

theorem gain_pair (p : S → ℝ) (r : S → J → ℝ) (unit : ∑ i, p i=1) :
    (∑ i, ∑ j, p i*p j * ∑ t, (r i t-r j t)^2) = 2*cellGain p r := by
  simp only [mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  have v (t : J) := variance_pair p (fun i => r i t) unit
  simp only [v,← mul_sum,sum_sub_distrib]
  unfold cellGain
  simp only [mul_sum]
  rw [sum_comm (f:=fun i t => p i*(r i t)^2)]

theorem gain_collision (p : S → ℝ) (r : S → J → ℝ) {D : ℝ}
    (non : ∀ i, 0 ≤ p i) (unit : ∑ i, p i=1)
    (diam : ∀ i j, ∑ t, (r i t-r j t)^2 ≤ D^2) :
    2*cellGain p r ≤ D^2*(1-coll p) := by
  classical
  have step (i j : S) : p i*p j * (∑ t, (r i t-r j t)^2) ≤
      D^2 * (p i*p j - if j=i then (p i)^2 else 0) := by
    by_cases h : j=i
    · subst j; simp [sq]
    · simp only [h,ite_false,sub_zero]
      rw [mul_comm (D^2)]
      exact mul_le_mul_of_nonneg_left (diam i j) (mul_nonneg (non i) (non j))
  have e := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => step i j
  rw [gain_pair p r unit] at e
  simpa only [← mul_sum,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,
    unit,mul_one,coll] using e

theorem gain_fibre (p : S → ℝ) (r : S → J → ℝ) {D : ℝ}
    (non : ∀ i, 0 ≤ p i) (unit : ∑ i, p i=1)
    (diam : ∀ i j, ∑ t, (r i t-r j t)^2 ≤ D^2) :
    cellGain p r ≤ (D^2/4)*min (ent p / log 2) (2*(1-1/(Fintype.card S:ℝ))) := by
  have h := gain_collision p r non unit diam
  have z := mul_le_mul_of_nonneg_left (collision_price p non unit) (sq_nonneg D)
  have hz : 0 < log 2 := log_pos (by norm_num)
  have card : (1:ℝ) ≤ (Fintype.card S:ℝ)*coll p := by
    have b := sum_mul_sq_le_sq_mul_sq univ (fun _ : S => (1:ℝ)) p
    simpa only [one_mul,unit,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,coll] using b
  have sc : 0 < (Fintype.card S:ℝ) := by
    by_contra! bad
    have p0 : (Fintype.card S:ℝ)=0 := le_antisymm bad (by positivity)
    rw [p0] at card
    norm_num at card
  have low : 1/(Fintype.card S:ℝ) ≤ coll p := (div_le_iff₀ sc).2 (by rwa [mul_comm])
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ D^2/4)]
  apply le_min
  · rw [← mul_div_assoc,le_div_iff₀ hz]
    linarith only [z,mul_le_mul_of_nonneg_right h hz.le]
  · linarith only [h,mul_le_mul_of_nonneg_left low (sq_nonneg D)]

theorem supply_count [DecidableEq I] (w : Y → ℝ) (p : Y → S → ℝ)
    (r : Y → S → J → ℝ) (D : Y → ℝ) (f : I → Y × S → ℝ) (g : I → J → ℝ)
    {γ : ℝ} (nw : ∀ y, 0 ≤ w y) (non : ∀ y i, 0 ≤ p y i)
    (unit : ∀ y, ∑ i, p y i=1)
    (diam : ∀ y i j, ∑ t, (r y i t - r y j t)^2 ≤ (D y)^2)
    (hw : white (fun m : Y × S => w m.1 * p m.1 m.2) f)
    (bound : ∀ i, (∑ t, (g i t)^2) ≤ 1)
    (gain : ∀ i, γ^2 ≤ (∑ t, g i t * corr (fun m : Y × S => w m.1 * p m.1 m.2)
        (f i) (fun m => r m.1 m.2 t))^2) :
    (Fintype.card I:ℝ)*γ^2 ≤ ∑ y, w y * ((∑ t, (∑ i, p y i * r y i t)^2) +
      (D y)^2/4 * min (ent (p y)/log 2) (2*(1-1/(Fintype.card S:ℝ)))) := by
  have h := low_block_count (fun m : Y × S => w m.1 * p m.1 m.2) f
    (fun t m => r m.1 m.2 t) g γ (fun m => mul_nonneg (nw m.1) (non m.1 m.2)) hw bound gain
  rw [Fintype.sum_prod_type] at h
  refine h.trans (sum_le_sum fun y _ => ?_)
  simp only [mul_assoc (w y),← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (nw y)
  exact sub_le_iff_le_add'.mp (gain_fibre (p y) (r y) (non y) (unit y) (diam y))

end
end Recall
