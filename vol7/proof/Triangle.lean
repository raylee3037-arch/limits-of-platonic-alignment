import Exposure

/-! Private choices before observing any payload. A row of nonnegative
L2 contributions has mass at most one by conditioning. It cannot give
every edge an overlap above 1/4 when the diagonal channel is absent. -/
namespace Suspension
noncomputable section
open Finset
open scoped Classical
variable {I : Type} [Fintype I]

theorem row_mass (a p w : I → ℝ) (hp : ∀ i, 0≤p i) (hw : ∀ i, 0≤w i)
    (joint : ∀ i, (a i)^2 ≤ p i*w i)
    (pmax : ∑ i, p i ≤ 1) (wmax : ∑ i, w i ≤ 1) :
    ∑ i, a i ≤ 1 := by
  have t := sum_sq_le_sum_mul_sum_of_sq_le_mul (r:=a) (f:=p) (g:=w) univ
    (fun i _ => hp i) (fun i _ => hw i) (fun i _ => joint i)
  nlinarith [mul_le_mul pmax wmax (sum_nonneg fun i _ => hw i) (by norm_num : (0:ℝ)≤1)]

theorem row_saturated (a p w : I → ℝ) (hp : ∀ i, 0≤p i) (hw : ∀ i, 0≤w i)
    (joint : ∀ i, (a i)^2 ≤ p i*w i)
    (pmax : ∑ i, p i ≤ 1) (wmax : ∑ i, w i ≤ 1) (full : ∑ i, a i = 1) :
    (∑ i, p i)=1 ∧ (∑ i, w i)=1 ∧ (∀ i, p i=a i ∧ w i=a i) := by
  have h (i) : 0 ≤ p i+w i-2*a i := by
    by_contra! s
    have g := joint i
    nlinarith [sq_nonneg (p i-w i),hp i,hw i,
      mul_neg_of_neg_of_pos s (by linarith [hp i,hw i] : 0<p i+w i+2*a i)]
  have t : 0 ≤ ∑ i, (p i+w i-2*a i) := sum_nonneg fun i _ => h i
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,full] at t
  refine ⟨by linarith,by linarith,fun i => ?_⟩
  have v : (∑ i, (p i+w i-2*a i)) = 0 := by
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,full]
    linarith
  have z := (sum_eq_zero_iff_of_nonneg fun i _ => h i).mp v i (mem_univ _)
  have q : p i=w i := by
    by_contra e
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr e),joint i,
      congrArg (fun x : ℝ => x^2) (show p i+w i=2*a i by linarith)]
  constructor <;> linarith

theorem quarter_obstruction [Nontrivial I] (a : I → I → ℝ) (nn : ∀ i j, 0≤a i j)
    (budget : ∀ i, ∑ j, a i j≤1) (missing : ∀ i, a i i=0) :
    ∃ i k, i≠k ∧ (∑ j, a i j*a k j) ≤ 1/4 := by
  obtain ⟨⟨i,k⟩,_,peak⟩ := exists_max_image (univ : Finset (I × I))
    (fun u => a u.1 u.2) univ_nonempty
  have top (r t : I) : a r t ≤ a i k := peak (r,t) (mem_univ _)
  by_cases eq : i=k
  · obtain ⟨x,y,h⟩ := exists_pair_ne I
    have e (j) : a x j=0 := le_antisymm ((top x j).trans (by rw [eq,missing])) (nn x j)
    exact ⟨x,y,h,by simp [e]⟩
  refine ⟨i,k,eq,?_⟩
  have cell (j) : a i j*a k j ≤ a i j*a i k - (if j=k then a i k*a i k else 0) := by
    by_cases u : j=k
    · simp [u,missing]
    rw [ite_eq_right u,sub_zero]
    exact mul_le_mul_of_nonneg_left (top k j) (nn _ _)
  have h := sum_le_sum (s:=univ) fun j _ => cell j
  rw [sum_sub_distrib,← sum_mul] at h
  simp only [sum_ite_eq',mem_univ,↓reduceIte] at h
  nlinarith [mul_le_mul_of_nonneg_right (budget i) (nn i k),sq_nonneg (a i k-1/2)]

theorem pair_mass {a b : ℝ} (x : 0≤a) (y : 0≤b) (h : 1/4≤a*b) :
    1≤a+b := by nlinarith [sq_nonneg (a-b)]

theorem equal_split {a b : ℝ} (h : 1/4≤a*b) (k : a+b≤1) (x : 0≤a) (y : 0≤b) :
    a=1/2 ∧ b=1/2 := by
  have e := pair_mass x y h
  have eq : a=b := by
    by_contra t
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr t),
      congrArg (fun u : ℝ => u^2) (show a+b=1 by linarith)]
  constructor <;> linarith

theorem saturating_triangle {a b c d e f : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) (he : 0≤e) (hf : 0≤f)
    (r : a+b≤1) (s : c+d≤1) (t : e+f≤1)
    (x : 1/4≤a*c) (y : 1/4≤b*e) (z : 1/4≤d*f) :
    a=1/2 ∧ b=1/2 ∧ c=1/2 ∧ d=1/2 ∧ e=1/2 ∧ f=1/2 := by
  have h := pair_mass ha hc x
  have i := pair_mass hb he y
  have j := pair_mass hd hf z
  have α := equal_split x (by linarith) ha hc
  have β := equal_split y (by linarith) hb he
  have γ := equal_split z (by linarith) hd hf
  exact ⟨α.1,β.1,α.2,γ.1,β.2,γ.2⟩

theorem common_covariance {a b c t : ℝ} (x : a+b=2*t) (y : a+c=2*t) (z : b+c=2*t) :
    a=t ∧ b=t ∧ c=t := by constructor <;> [linarith;constructor <;> linarith]

end
end Suspension
