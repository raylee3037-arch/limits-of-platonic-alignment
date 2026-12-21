import Information

/-! The conditional second moment can increase through a private release.
We charge its log to actual conditional entropy and its square-root tail
to the peak number of states. -/
namespace Recall
noncomputable section
open Finset Real

variable {A Y S : Type} [Fintype A] [Fintype Y] [Fintype S]

def densitySq (r : A → ℝ) := (Fintype.card A : ℝ) * coll r

theorem one_fibre_energy (p : S → ℝ) (v : S → A → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hv : ∀ s a, 0 ≤ v s a) :
    ∑ s, p s * (p s * densitySq (v s)) ≤
    densitySq (fun a => ∑ s, p s * v s a) := by
  have e : ∑ s, ∑ a, (p s * v s a)^2 ≤ ∑ a, (∑ s, p s * v s a)^2 := by
    rw [sum_comm]
    apply sum_le_sum
    intro a _
    exact sum_sq_le_sq_sum_of_nonneg (fun s _ => mul_nonneg (hp s) (hv s a))
  apply le_trans _ (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) (Fintype.card A)))
  unfold densitySq coll
  simp only [mul_sum,mul_pow]
  apply sum_le_sum
  intro s _
  exact sum_le_sum (fun a _ => by ring_nf; exact le_rfl)

variable {M : Type} [Fintype M]
theorem posterior_peak (p a w : M → ℝ) {b K L : ℝ}
    (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, 0 < a i)
    (hw : ∀ i, 0 ≤ w i) (uw : ∀ i, w i ≤ 1)
    (hK : 0 < K) (hb : 0 ≤ b)
    (count : ∑ i, p i / a i ≤ b)
    (bill : (∑ i, p i * w i * a i) * K ≤ L) :
    (∑ i, p i*w i)^2 * K ≤ b * L := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (r:=fun i => p i*w i)
    (f:=fun i => p i/a i) (g:=fun i => p i*w i*a i) univ
    (fun i _ => div_nonneg (hp i) (ha i).le)
    (fun i _ => mul_nonneg (mul_nonneg (hp i) (hw i)) (ha i).le) (by
      intro i _
      have ne := (ha i).ne'
      rw [show p i / a i * (p i * w i * a i) = p i ^ 2 * w i by field_simp, mul_pow]
      have z : (w i)^2 ≤ w i := by
        rw [sq]
        exact mul_le_of_le_one_right (hw i) (uw i)
      exact mul_le_mul_of_nonneg_left z (sq_nonneg _))
  have nn := sum_nonneg (s:=univ) (fun i _ =>
    mul_nonneg (mul_nonneg (hp i) (hw i)) (ha i).le)
  calc
    _ ≤ (b * (∑ i, p i*w i*a i))*K :=
      mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right count nn)) hK.le
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left bill hb

theorem joint_cost (p a B w : M → ℝ) {b K L : ℝ}
    (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, 0 < a i) (ua : ∀ i, a i ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (uw : ∀ i, w i ≤ 1)
    (hK : 0 < K) (hL : 0 < L) (hb : 0 ≤ b)
    (mass : 0 < ∑ i, p i*w i) (count : ∑ i, p i / a i ≤ b)
    (cell : ∀ i, w i * K ≤ B i) (energy : ∑ i, p i * (a i * B i) ≤ L) :
    (∑ i, p i*w i)^2 * K ≤ b * L ∧
    (∑ i, p i*w i) * log ((∑ i, p i*w i)*K/L) ≤ -∑ i, p i*log (a i) := by
  have bill : (∑ i, p i*w i*a i)*K ≤ L := by
    rw [sum_mul]
    refine le_trans (sum_le_sum (fun i _ => ?_)) energy
    have z := mul_le_mul_of_nonneg_left (cell i) (mul_nonneg (hp i) (ha i).le)
    linarith only [z]
  exact ⟨posterior_peak p a w hp ha hw uw hK hb count bill,
    entropy_price p a w hp ha ua hw uw hK hL mass bill⟩

theorem full_mass_necessity {K b L h : ℝ} (hk : 0 < K) (hl : 0 < L)
    (peak : (1:ℝ)^2*K ≤ b*L) (entropy : 1*log (1*K/L) ≤ h) :
    K / L ≤ b ∧ log K - log L ≤ h := by
  simp only [one_pow, one_mul] at peak entropy
  exact ⟨(div_le_iff₀ hl).2 peak, by rwa [← log_div hk.ne' hl.ne']⟩

theorem charge_scale {J floor price worst : ℝ} (h : 0 ≤ J)
    (lo : floor ≤ price) (hi : price ≤ worst) :
    J*floor ≤ J*price ∧ J*price ≤ J*worst :=
  ⟨mul_le_mul_of_nonneg_left lo h, mul_le_mul_of_nonneg_left hi h⟩

end
end Recall
