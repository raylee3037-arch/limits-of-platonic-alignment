import PosteriorCost
import WhiteEnergy
/-! A high-gain family measured by posterior probes. The label law is
uniform. The selected probes can be any orthonormal contrasts, including
distinct real characters and a constant. -/
namespace Recall
noncomputable section
open Finset Real
variable {M A I : Type} [Fintype M] [Fintype A] [Fintype I]

def probeMean (v : A → ℝ) (z : A → ℝ) := ∑ a, v a * z a

theorem probe_bound [DecidableEq I] (N : ℝ) (hN : 0 < N) (z : I → A → ℝ)
    (orth : white (fun _ => 1/N) z) (v : A → ℝ) :
    ∑ i, (probeMean v (z i))^2 ≤ N * coll v := by
  have g := weighted_bessel (fun _ : A => 1/N) z (fun _ => by positivity)
    orth (fun a => N * v a)
  have e (i : I) : corr (fun _ => 1/N) (z i) (fun a => N*v a) = probeMean v (z i) := by
    unfold corr probeMean
    exact sum_congr rfl (fun a _ => by field_simp)
  simp only [e] at g
  apply g.trans
  unfold coll
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  apply le_of_eq
  field_simp

theorem probe_variance (p f g : M → ℝ) (hp : ∀ m, 0 ≤ p m)
    (unit : ∑ m, p m*(f m)^2 = 1) :
    (corr p f g)^2 ≤ ∑ m, p m*(g m)^2 := by
  have e := sum_sq_le_sum_mul_sum_of_sq_le_mul (r:=fun m => p m*f m*g m)
    (f:=fun m => p m*(f m)^2) (g:=fun m => p m*(g m)^2) univ
    (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
    (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
    (fun i _ => le_of_eq (by ring))
  rwa [unit,one_mul] at e

def captured (z : I → A → ℝ) (v : M → A → ℝ) (K : ℝ) (m : M) :=
  (∑ i, (probeMean (v m) (z i))^2)/K

theorem captures_mass (p : M → ℝ) (z : I → A → ℝ) (v : M → A → ℝ)
    (f : I → M → ℝ) (t : I → ℝ) {K : ℝ}
    (hK : 0 < K) (hp : ∀ m, 0 ≤ p m) (unit : ∀ i, ∑ m, p m*(f i m)^2=1)
    (gain : ∀ i, (t i)^2 ≤ (corr p (f i) (fun m => probeMean (v m) (z i)))^2) :
    (∑ i, (t i)^2) / K ≤ ∑ m, p m * captured z v K m := by
  have e := sum_le_sum (s:=univ) (fun i _ => (gain i).trans
    (probe_variance p (f i) (fun m => probeMean (v m) (z i)) hp (unit i)))
  rw [sum_comm] at e
  apply (div_le_div_of_nonneg_right e hK.le).trans_eq
  unfold captured
  simp only [div_eq_mul_inv, sum_mul,mul_sum,mul_assoc]

theorem probe_joint [DecidableEq I] (p a : M → ℝ) (z : I → A → ℝ)
    (v : M → A → ℝ) (f : I → M → ℝ) (t : I → ℝ) {K N b L : ℝ}
    (hK : 0 < K) (kCard : (Fintype.card I:ℝ) = K)
    (hN : 0 < N) (hL : 0 < L) (hb : 0 ≤ b)
    (hp : ∀ m, 0 ≤ p m) (ha : ∀ m, 0 < a m) (ua : ∀ m, a m ≤ 1)
    (orth : white (fun _ => 1/N) z)
    (range : ∀ m i, (probeMean (v m) (z i))^2 ≤ 1)
    (unit : ∀ i, ∑ m, p m*(f i m)^2=1)
    (gain : ∀ i, (t i)^2 ≤ (corr p (f i) (fun m => probeMean (v m) (z i)))^2)
    (nz : 0 < ∑ i, (t i)^2)
    (count : ∑ m, p m / a m ≤ b)
    (energy : ∑ m, p m * (a m * (N*coll (v m))) ≤ L) :
    ∃ w : ℝ, (∑ i, (t i)^2)/K ≤ w ∧ w^2*K ≤ b*L ∧
      w * log (w*K/L) ≤ -∑ m, p m * log (a m) := by
  have m := captures_mass p z v f t hK hp unit gain
  refine ⟨_,m,joint_cost p a (fun m => N*coll (v m)) (captured z v K)
      hp ha ua ?_ ?_ hK hL hb ((div_pos nz hK).trans_le m) count ?_ energy⟩
  · intro i
    exact div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) hK.le
  · intro i
    have e := sum_le_sum (s:=univ) (fun j _ => range i j)
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one,kCard] at e
    exact (div_le_one hK).2 e
  · intro i
    unfold captured
    rw [div_mul_cancel₀ _ hK.ne']
    exact probe_bound N hN z orth (v i)
end
end Recall
