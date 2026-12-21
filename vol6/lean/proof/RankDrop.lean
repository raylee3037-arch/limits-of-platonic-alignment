import Four
import Mathlib.Tactic.FieldSimp

/-! Loss of rank can destabilize a trainable affine predictor.
In the native orthonormal basis the centered current code is proportional
to (a,c), while the conditional target mean is proportional to (a,b). -/
namespace Stable
noncomputable section

def affineGap (a b c p : ℝ) := c^2+(p*a-a)^2+(p*c-b)^2

theorem affine_gap_nonnegative (a b c p : ℝ) : 0 ≤ affineGap a b c p := by
  unfold affineGap
  positivity

theorem affine_gap_zero {a b c p : ℝ} (f : frame a b c) :
    affineGap a b c p = 0 ↔ (D a = 0 ∧ p = 1) := by
  unfold affineGap
  have k := sign_bounds f
  constructor
  · intro h
    have c0 : c = 0 := by nlinarith [sq_nonneg (p*a-a),sq_nonneg (p*c-b)]
    have b0 : b = 0 := by rw [c0] at h;nlinarith [sq_nonneg (p*a-a)]
    have eq : p*a=a := by nlinarith [sq_nonneg c,sq_nonneg (p*c-b)]
    have ne : a ≠ 0 := by
      unfold frame at f
      intro t
      rw [b0,c0,t] at f
      norm_num at f
    exact ⟨by nlinarith [k.1,k.2],mul_right_cancel₀ ne (eq.trans (one_mul a).symm)⟩
  rintro ⟨h,rfl⟩
  have u : b = 0 := by nlinarith [k.1,sq_nonneg c]
  have v : c = 0 := by nlinarith [k.1,sq_nonneg b]
  simp [u,v]

theorem affine_gap_escape {δ R : ℝ} (d : 0 < δ) (p : 0 < R) :
    ∃ a b c q : ℝ, frame a b c ∧ R < q ∧ affineGap a b c q < δ ∧ D a = 2 := by
  obtain ⟨c,cp,u⟩ := exists_between
    (lt_min (lt_min d (show (0:ℝ) < 1/2 by norm_num)) (by positivity : (0:ℝ) < 1/2/R))
  obtain ⟨a,b⟩ := lt_min_iff.mp u
  obtain ⟨lo,hi⟩ := lt_min_iff.mp a
  let v := Real.sqrt (1-c^2)
  have vp : 0 ≤ v := Real.sqrt_nonneg _
  have ve : v^2 = 1-c^2 := Real.sq_sqrt (by nlinarith)
  have v1 : 1/2 < v := by nlinarith
  refine ⟨0,v,c,v/c,by unfold frame;nlinarith,?_,?_,by simp [D]⟩
  · rw [lt_div_iff₀ cp]
    exact (mul_comm _ _).trans_lt (((lt_div_iff₀ p).mp b).trans v1)
  rw [affineGap,div_mul_cancel₀ _ cp.ne']
  nlinarith

theorem rank_alignment_price {a b c p : ℝ} (f : frame a b c) :
    D a ≤ 4*(1+p^2)*affineGap a b c p := by
  have h : c^2+(p*c-b)^2 ≤ affineGap a b c p := by
    unfold affineGap
    linarith [sq_nonneg (p*a-a)]
  have k := tangent_conflict (d := p*c) (r := p) f h (by rw [mul_pow])
  exact k.trans_eq (by ring)

end
end Stable
