import Early

/-! Rigid early cells survive small pointwise errors. The coefficient and
refinement calculations use the signs and order of the maximizing coordinates. -/
namespace Release

theorem three_caps {a b c u v w : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (au : u+b+c ≤ 1) (bv : a+v+c ≤ 1) (cw : a+b+w ≤ 1) :
    2*(a+b+c) ≤ 3 ∧
    (a-u ≥ a+b+c-1 ∧ b-v ≥ a+b+c-1 ∧ c-w ≥ a+b+c-1) ∧
    (a-(a+b+c-1))+(b-(a+b+c-1))+(c-(a+b+c-1)) = 1-2*(a+b+c-1) := by
  constructor
  · linarith
  exact ⟨⟨by linarith,by linarith,by linarith⟩,by ring⟩

theorem lock_weight {M a : ℝ} (mix : M ≤ (1-a)*1+a*(3/2)) (ha : 0 ≤ a) :
    2*max (M-1) 0 ≤ a := by
  rcases le_total (M-1) 0 with h|h
  · rw [max_eq_right h]; simpa using ha
  · rw [max_eq_left h]; linarith

theorem lock_price {M a H : ℝ} (mix : M ≤ (1-a)*1+a*(3/2)) (ha : 0 ≤ a)
    (concave : (1-a)*5+a*(45/8) ≤ H) : 5+5/8*(2*max (M-1) 0) ≤ H := by
  linarith [lock_weight mix ha]

theorem paired_zero_equations {a b d : ℝ}
    (one : |a+b| ≤ d) (two : |a-b| ≤ d) : |a| ≤ d ∧ |b| ≤ d := by
  simp only [abs_le] at *
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem three_errors {a b c d : ℝ}
    (ab : |a+b| ≤ d) (ac : |a+c| ≤ d) (bc : |b+c| ≤ d) :
    |a| ≤ 3*d/2 ∧ |b| ≤ 3*d/2 ∧ |c| ≤ 3*d/2 := by
  simp only [abs_le] at *
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem missing_state_floor {a b c e d Xi : ℝ}
    (a1 : |a| ≤ 3*d/2) (b1 : |b| ≤ 3*d/2) (small : |c| ≤ d) (res : |e| ≤ d)
    (lose : 1 ≤ |a+b+c+e|) (control : d^2 ≤ 64*30*Xi) : 1/48000 ≤ Xi := by
  simp only [abs_le] at a1 b1 small res
  have L : 1 ≤ 5*d := by
    rcases le_total 0 (a+b+c+e) with h|h
    · rw [abs_of_nonneg h] at lose; linarith
    · rw [abs_of_nonpos h] at lose; linarith
  nlinarith

theorem early_fee {a n h : ℝ} (quota : a ≤ n)
    (resources : (1-n)*5+n*(45/8) ≤ h) : 5+5*a/8 ≤ h := by linarith

theorem late_contact {r α t : ℝ} (forced : t ≤ (1-α)+α*r)
    (small : r ≤ 1/4) (h : 0 ≤ α) : t ≤ 1-3*α/4 := by
  nlinarith

end Release
