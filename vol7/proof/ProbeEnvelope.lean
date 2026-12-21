import Exposure

/-! The lower convex envelope for the observable residual. A posterior
on the marked keys has at most b-1 active entries unless the entire
posterior is supported there. The last point has a different tangent. -/
namespace Suspension
noncomputable section
open Finset
variable {I Y : Type} [Fintype I] [Fintype Y]

theorem marked_sq {p : I → ℝ} {b : ℕ} (k : Few p b) :
    (∑ i, p i)^2 ≤ (b:ℝ) * ∑ i, p i^2 := by
  obtain ⟨s,h,e⟩ := k
  have m : (∑ i ∈ s, p i)=∑ i, p i := sum_subset (subset_univ s) (fun i _ z => e i z)
  have v : (∑ i ∈ s, p i^2)=∑ i, p i^2 :=
    sum_subset (subset_univ s) (fun i _ z => by rw [e i z];norm_num)
  have f := sq_sum_le_card_mul_sum_sq (s:=s) (f:=p)
  rw [m,v] at f
  exact f.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity))

theorem marked_support {p : I → ℝ} {b : ℕ} (h : 0<b)
    (limit : Few p (b-1) ∨ ((∑ i, p i)=1 ∧ Few p b)) :
    (∑ i, p i)^2≤((b:ℝ)-1)*(∑ i, p i^2) ∨
      ((∑ i, p i)=1 ∧ 1≤(b:ℝ)*(∑ i, p i^2)) := by
  rcases limit with k|⟨q,k⟩
  · left
    simpa [Nat.cast_sub h] using marked_sq k
  exact Or.inr ⟨q,collision_cost q k⟩

theorem probe_tangent {B c r s : ℝ} (b : 1<B)
    (below : 1≤B*(1-s)^2)
    (cells : r^2≤(B-1)*c ∨ (r=1 ∧ 1≤B*c)) :
    2*s*r-s^2≤(B-1)*c := by
  rcases cells with a|⟨e,q⟩
  · nlinarith [sq_nonneg (r-s)]
  rw [e]
  have one : 1≤B := b.le
  apply le_of_mul_le_mul_left _ (show 0<B by linarith)
  nlinarith [mul_le_mul_of_nonneg_left q (sub_nonneg.mpr one)]

theorem probe_curve {B c r t : ℝ} (b : 1<B)
    (meet : B*(1-t)^2=1) (tt : t<1)
    (cells : r^2≤(B-1)*c ∨ (r=1 ∧ 1≤B*c)) (μ : ℝ) :
    2*min μ t*r-(min μ t)^2≤(B-1)*c := by
  have h : 1≤B*(1-min μ t)^2 := by
    rw [←meet]
    exact mul_le_mul_of_nonneg_left (by nlinarith [min_le_right μ t]) (by linarith)
  exact probe_tangent b h cells

theorem curve_average {p : Y → I → ℝ} {w : Y → ℝ} {t μ : ℝ} {b : ℕ}
    (hb : 1<b) (nn : ∀ y, 0≤w y) (sumw : ∑ y, w y=1)
    (prior : (∑ y, w y*(∑ i, p y i))=μ)
    (limit : ∀ y, Few (p y) (b-1) ∨ ((∑ i, p y i)=1 ∧ Few (p y) b))
    (meet : b*(1-t)^2=1) (tt : t<1) :
    (if μ≤t then μ^2 else 2*t*μ-t^2)≤
       ((b:ℝ)-1)*(∑ y, w y*(∑ i, p y i^2)) := by
  let s := min μ t
  have h (y : Y) : 2*s*(w y*(∑ i, p y i))-s^2*w y ≤
      ((b:ℝ)-1)*(w y*(∑ i, p y i^2)) := by
    have k := probe_curve (by exact_mod_cast hb) meet tt
      (marked_support (by omega) (limit y)) μ
    have hp := nn y
    unfold s
    linear_combination (w y)*k
  have k := sum_le_sum (s:=univ) fun y _ => h y
  rw [sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,prior,sumw,mul_one] at k
  apply le_trans _ k
  split
  next e => rw [show s=μ from min_eq_left e]; nlinarith
  next e => rw [show s=t from min_eq_right (by linarith)]

theorem tangent_point {B t y : ℝ} (meet : B*(1-t)^2=1)
    (c : B*y=1) : 2*t*1-t^2=(B-1)*y := by
  have hn : B≠0 := by intro e; rw [e,zero_mul] at c; norm_num at c
  apply mul_left_cancel₀ hn
  linear_combination (1-B)*c - meet

theorem two_posterior_mix (t a u : ℝ) (mean : a*t+(1-a)=u)
    (c : ℝ) (line : 2*t-t^2=c) :
    a*t^2+(1-a)*c=2*t*u-t^2 := by rw [←mean,←line];ring
end
end Suspension
