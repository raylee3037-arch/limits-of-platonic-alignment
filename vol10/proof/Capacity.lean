import Information

/-! Finite likelihood bounds in nats. All masses, including zero rows, are allowed. -/
namespace Release
noncomputable section
open Finset Real
variable {X M : Type} [Fintype X] [Fintype M]

theorem row_entropy (p w : X → ℝ) {Z : ℝ}
    (hp : ∀ x, 0 ≤ p x) (norm : ∑ x, p x = 1)
    (hw : ∀ x, 0 < w x) (hz : 0 < Z)
    (cap : (∑ x, if 0 < p x then w x else 0) ≤ Z) :
    ent p ≤ log Z - ∑ x, p x * log (w x) := by
  have avg : (∑ x, p x * (w x / p x)) ≤ (∑ x, p x) * Z := by
    rw [norm,one_mul]
    refine le_trans (sum_le_sum fun x _ => ?_) cap
    rcases (hp x).eq_or_lt with h|h
    · rw [← h]; simp
    · simp only [h, ite_true, mul_div_cancel₀ _ h.ne', le_refl]
  have step := weighted_log_bound p (fun x => w x / p x) hp
    (fun x h => div_pos (hw x) h) hz avg
  have pt (x : X) :
      p x * log (w x / p x) = p x * log (w x) - p x * log (p x) := by
    rcases (hp x).eq_or_lt with h|h
    · rw [← h]; simp
    · rw [log_div (hw x).ne' h.ne',mul_sub]
  simp only [pt, sum_sub_distrib, norm, one_mul] at step
  unfold ent
  linarith

theorem row_equality (p w : X → ℝ) {Z : ℝ}
    (hp : ∀ x, 0 ≤ p x) (norm : ∑ x, p x = 1)
    (hw : ∀ x, 0 < w x) (hz : 0 < Z)
    (matchW : ∀ x, 0 < p x → p x = w x / Z) :
    ent p = log Z - ∑ x, p x * log (w x) := by
  have pt (x : X) : p x * log (p x) = p x * log (w x) - p x * log Z := by
    rcases (hp x).eq_or_lt with h|h
    · rw [←h]; simp
    · rw [matchW x h,log_div (hw x).ne' hz.ne',mul_sub]
  simp only [ent,pt,sum_sub_distrib,← sum_mul,norm,one_mul,neg_sub]

theorem active_dual (v w : X → ℝ) (mass : M → ℝ) (p : M → X → ℝ) {Z : ℝ}
    (hm : ∀ m, 0 ≤ mass m) (hp : ∀ m x, 0 ≤ p m x) (norm : ∀ m, ∑ x, p m x = 1)
    (hw : ∀ x, 0 < w x) (uw : ∀ x, w x ≤ 1) (hz : 0 < Z)
    (cap : ∀ m, (∑ x, if 0 < p m x then w x else 0) ≤ Z)
    (cover : ∀ x, (∑ m, mass m * p m x) ≤ v x) :
    (∑ m, mass m * ent (p m)) ≤ (∑ m, mass m) * log Z - ∑ x, v x * log (w x) := by
  have h := sum_le_sum (s:=univ) fun m _ =>
    mul_le_mul_of_nonneg_left (row_entropy (p m) w (hp m) (norm m) hw hz (cap m)) (hm m)
  simp only [mul_sub,sum_sub_distrib,← sum_mul, mul_sum, ← mul_assoc] at h
  rw [sum_comm (f:=fun m x => mass m * p m x * log (w x))] at h
  simp only [← sum_mul] at h
  exact h.trans (sub_le_sub_left (sum_le_sum fun x _ =>
    mul_le_mul_of_nonpos_right (cover x) (log_nonpos (hw x).le (uw x))) _)

theorem active_equality (v w : X → ℝ) (mass : M → ℝ) (p : M → X → ℝ) {Z : ℝ}
    (hp : ∀ m x, 0 ≤ p m x) (norm : ∀ m, ∑ x, p m x = 1)
    (hw : ∀ x, 0 < w x) (hz : 0 < Z)
    (matchW : ∀ m, mass m ≠ 0 → ∀ x, 0 < p m x → p m x = w x / Z)
    (tight : ∀ x, (∑ m, mass m * p m x) = v x ∨ w x = 1) :
    (∑ m, mass m * ent (p m)) = (∑ m, mass m) * log Z - ∑ x, v x * log (w x) := by
  have pt (m : M) : mass m * ent (p m) =
      mass m * log Z - ∑ x, mass m * p m x * log (w x) := by
    by_cases h : mass m = 0
    · simp [h]
    · rw [row_equality (p m) w (hp m) (norm m) hw hz (matchW m h),mul_sub,mul_sum]
      simp only [mul_assoc]
  simp only [pt,sum_sub_distrib,← sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul]
  rcases tight x with h|h
  · rw [h]
  · simp [h]

theorem full_event_lower (p v : X → ℝ) {c : ℝ}
    (hp : ∀ x, 0 ≤ p x) (norm : ∑ x, p x = 1)
    (hv : ∀ x, 0 < v x) (hc : 0 < c)
    (support : (∑ x, if 0 < p x then v x else 0) ≤ c) :
    -log c ≤ -ent p - ∑ x, p x * log (v x) := by
  linarith only [row_entropy p v hp norm hv hc support]

end
end Release
