import Stability

/-! In the experiment with a fully revealed candidate the mismatch term
is smaller. This gives a uniform first-order constant for the RMS angle. -/
namespace Relations
noncomputable section
variable {p x y r d η s : ℝ}

theorem sharp_inequality (hp : 0≤p) (h : p≤1/64) (hr : 0≤r)
    (hη : 0≤η) (hy : 0≤y) (hd : 0≤d) (hδ : d^2≤32*p)
    (upper : s ≤ (1-p)^2-((1-p)^2-16*p^2)*r^2-32*(1-p)*y^2 +
      (x+d*y)^2+2*(1+3*p)*(x+d*y)*r)
    (lower : (1-p)^2+(2-6*p)*x^2 ≤ s+η) :
    (r-x)^2+16*y^2 ≤ 80*p*x^2+2*η := by
  have hm : 2*d*y*(x+(1+3*p)*r) ≤ 15*y^2+32*p/15*(x+(21:ℝ)/20*r)^2 := by
    have a : 1+3*p ≤ 21/20 := by linarith
    have c := mul_le_mul_of_nonneg_right a hr
    have ex := mul_le_mul_of_nonneg_left (add_le_add_right c x)
        (show 0 ≤ 2*d*y by positivity)
    have b := mul_le_mul_of_nonneg_right hδ (sq_nonneg (x+21/20*r))
    linarith only [ex,b,sq_nonneg (15*y-d*(x+21/20*r))]
  have hyy : 16 ≤ 32-32*p-d^2-15 := by linarith
  have hrr : 2*p+15*p^2≤9/4*p := by nlinarith
  have comb : (r-x)^2+16*y^2 ≤ 14*p*(x^2+r^2)+η := by
    linarith only [upper, lower, hm,
      mul_le_mul_of_nonneg_right hyy (sq_nonneg y),
      mul_le_mul_of_nonneg_right hrr (sq_nonneg r),
      mul_nonneg hp (sq_nonneg (x-r)),mul_nonneg hp (sq_nonneg x),mul_nonneg hp (sq_nonneg r)]
  have ja := mul_nonneg hp (sq_nonneg (r-2*x))
  have jb := mul_le_mul_of_nonneg_right h (sq_nonneg (r-x))
  linarith only [hη,comb,ja,jb,sq_nonneg (r-x),sq_nonneg y,mul_nonneg hp (sq_nonneg x)]

end
end Relations
