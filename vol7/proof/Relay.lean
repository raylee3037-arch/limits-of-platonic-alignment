import Exposure

/-! Restrictions on EVERY stochastic release by a station under the
uniform three-edge schedule. a and b are means of the minority
posterior on the two different majority events. -/
namespace Suspension
noncomputable section
open Finset
variable {Y : Type} [Fintype Y]

theorem odds_tangent {x a v : ℝ} (low : x<1)
    (defv : (1-x)*v=x) : x-a^2 ≤ (1-a)^2*v := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr low)
  linarith only [congrArg (fun t : ℝ => (1-a)^2*t) defv,sq_nonneg (a-x)]

theorem mean_odds {p x d : Y → ℝ} {a : ℝ}
    (pn : ∀ y, 0≤p y) (pp : ∑ y, p y=1)
    (mean : ∑ y, p y*x y=a) (low : a<1)
    (od : ∀ y, 0<p y → x y<1 ∧ (1-x y)*d y=x y) :
    a ≤ (1-a)*∑ y, p y*d y := by
  have h : ∀ y, p y*x y-p y*a^2 ≤ (1-a)^2*(p y*d y) := by
    intro y
    rcases (pn y).eq_or_lt with h|h
    · rw [←h];simp
    obtain ⟨v,t⟩ := od y h
    linarith only [mul_le_mul_of_nonneg_left (odds_tangent (a:=a) v t) h.le]
  have k := sum_le_sum (s:=univ) fun i _ => h i
  rw [sum_sub_distrib,←sum_mul,←mul_sum,mean,pp] at k
  apply le_of_mul_le_mul_left _ (sub_pos.mpr low)
  linarith only [k]

theorem release_capacity {p r x d : Y → ℝ} {a b : ℝ}
    (pn : ∀ y, 0≤p y) (pp : ∑ y, p y=1)
    (rn : ∀ y, 0≤r y) (rr : ∑ y, r y=1)
    (ma : ∑ y, p y*x y=a) (mb : ∑ y, r y*x y=b)
    (la : a<1) (lb : b<1)
    (od : ∀ y, 0<p y+r y → x y<1 ∧ (1-x y)*d y=x y)
    (budget : ∑ y, (p y+r y)*d y≤1) : 0 ≤ 1-2*(a+b)+3*a*b := by
  have u := mean_odds pn pp ma la (d:=d) (fun y h => od y (by linarith [rn y]))
  have v := mean_odds rn rr mb lb (d:=d) (fun y h => od y (by linarith [pn y]))
  simp only [add_mul,sum_add_distrib] at budget
  linarith only [mul_le_mul_of_nonneg_right u (sub_nonneg.mpr lb.le),
    mul_le_mul_of_nonneg_right v (sub_nonneg.mpr la.le),
    mul_le_mul_of_nonneg_right budget (mul_nonneg (sub_nonneg.mpr la.le) (sub_nonneg.mpr lb.le))]

theorem relay_lower {a b A B : ℝ} (price : 0≤1-2*(a+b)+3*a*b)
    (equal_sums : a+b=A+B) (order : A≤B) (sharp : 1-2*(A+B)+3*A*B=0) :
    A≤a := by
  by_contra! h
  have v : 0<B-a := by linarith
  linarith only [price,sharp,equal_sums,
    congrArg (fun t : ℝ => a*t) equal_sums,mul_pos (sub_pos.mpr h) v]

theorem relay_eigen {T k m : ℝ}
    (eig₁ : 2-T+T*k=3*m) (eig₂ : T+(1-T)*k=3*m*k) :
    T*(1-k^2)=k := by
  linarith only [eig₂,congrArg (fun t : ℝ => t*k) eig₁]

theorem endpoint_price {k f g a m : ℝ}
    (left : f*m = 1-(1-k)*a) (right : g*(1+k^2) = 3*m*k) :
    f*g*(1+k^2) = 3*k*(1-(1-k)*a) := by
  linarith only [congrArg (fun t : ℝ => f*t) right,congrArg (fun t : ℝ => 3*k*t) left]

theorem relay_sharp {u A B : ℝ} (a : (1+u)*A=u) (b : (2-u)*B=1-u) :
    1-2*(A+B)+3*A*B=0 := by
  linear_combination (B-1)*a + (A-1)*b

end
end Suspension
