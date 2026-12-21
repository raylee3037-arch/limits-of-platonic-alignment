import Differential

/-! Compare unrestricted heads trained on two different observations of the
same physical event. A projection between the two physical reversals is
specific to the observer. Bound its effect before using the scalar secant. -/
namespace Release
noncomputable section
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem middle_projection {E : Type} [AddCommGroup E] [Module ℝ E]
    (B W J D : E →ₗ[ℝ] E) (z : E)
    (DB : ∀ v, D (B v) = 0) (DJ : ∀ v, D (J v) = 0)
    (BD : ∀ v, B (D v) = 0) (JD : ∀ v, J (D v) = 0) (q : ℝ) :
    let T := (1-q-16*q^2) • B + (16*q^2) • J + q • W
    T (D (T z)) = (q^2) • W (D (W z)) := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    DB, DJ, BD, JD, smul_zero, zero_add, smul_smul, sq]

theorem lifted_penalty {q b c r s : ℝ} (z left right : V)
    (hq : q^2 ≤ b^2) (hc : 0 ≤ c) (hr : r ≤ c/24)
    (hz : ‖z‖ ≤ s) (hl : ‖left‖ ≤ c+r) (hh : ‖right‖ ≤ c+r) :
    |⟪z, (q^2) • (left-right)⟫_ℝ| ≤ (21/10)*b^2*c*s := by
  have hs := (norm_nonneg z).trans hz
  have pair : ‖left-right‖ ≤ 21/10*c := by
    linarith only [norm_sub_le left right,hl,hh,hr,hc]
  have scale : ‖(q^2) • (left-right)‖ ≤ b^2*(21/10*c) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul hq pair (norm_nonneg _) (sq_nonneg _)
  refine (abs_real_inner_le_norm z _).trans ?_
  calc
    _ ≤ s*(b^2*(21/10*c)) := mul_le_mul hz scale (norm_nonneg _) hs
    _ = _ := by ring

theorem unrestricted_gap {p a b c d δ s L : ℝ}
    (hb : 0 < b) (ap : a ≤ p) (hc : 0 ≤ c)
    (hδ : 0 ≤ δ) (hs : 79/200*(p*c) ≤ s)
    (diff : 3/10*d*c*s ≤ L)
    (comparison : L ≤ 25*Real.sqrt 3*b*δ + (21/10)*b^2*c*s) :
    a/(400*b)*max 0 (d-7*b^2)*c^2 ≤ δ := by
  rcases le_total (d-7*b^2) 0 with low|high
  · simpa [max_eq_left low] using hδ
  rw [max_eq_right high]
  apply different_history_gap hb ap hc high hδ hs (L:=25*Real.sqrt 3*b*δ) _ le_rfl
  nlinarith only [diff,comparison]

theorem approximate_identity {p c e s r : ℝ}
    (hp : 0 < p) (up : p ≤ 1/64) (hc : 0 ≤ c) (cc : c^2 ≤ 3)
    (he : e ≤ 4*p*c) (hs : s ≤ 8*(p*c)/3)
    (resid : (1-p)*r ≤ p*e+24*p^2*c*s) :
    r ≤ 6*p^2*c := by
  have c0 : c ≤ 7/4 := by nlinarith only [cc]
  have sg : s ≤ 7/96 := by
    nlinarith only [hs,mul_le_mul up c0 hc (by norm_num : (0:ℝ) ≤ 1/64)]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-p)
  nlinarith only [resid,mul_le_mul_of_nonneg_left he hp.le,
    mul_le_mul_of_nonneg_left sg (by positivity : (0:ℝ) ≤ p^2*c),
    mul_le_mul_of_nonneg_right up (by positivity : (0:ℝ) ≤ p^2*c),
    (by positivity : (0:ℝ) ≤ p^2*c)]

theorem mixed_gap {p a b c d δ s : ℝ}
    (hb : 0 < b) (ap : a ≤ p) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hs : 79/200*(p*c) ≤ s)
    (comparison : 3/10*d*c*s ≤ 25*Real.sqrt 3*b*δ + 6*b^2*c*s) :
    a/(400*b)*max 0 (d-20*b^2)*c^2 ≤ δ := by
  rcases le_total (d-20*b^2) 0 with low|high
  · simpa [max_eq_left low] using hδ
  rw [max_eq_right high]
  apply different_history_gap hb ap hc high hδ hs (L:=25*Real.sqrt 3*b*δ) _ le_rfl
  nlinarith only [comparison]

end
end Release
