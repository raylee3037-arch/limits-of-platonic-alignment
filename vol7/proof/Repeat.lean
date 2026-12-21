import Channels

/-! B is the unnormalized same-choice positive table. Row balance and
support connectivity characterize a constant simple leading mode. -/
namespace Suspension
noncomputable section
open Finset
variable {R : Type} [Fintype R]

def Joined (B : R → R → ℝ) : Prop :=
  ∀ f : R → ℝ, (∀ r t, 0 < B r t → f r=f t) → ∀ r t, f r=f t

def ConstantTop (b : R → ℝ) (B : R → R → ℝ) (c : ℝ) : Prop :=
  (∀ f, tableScore B f ≤ c*quad b f) ∧
    ∀ f, tableScore B f = c*quad b f → ∀ r t, f r=f t

theorem repeat_form {b : R → ℝ} {B : R → R → ℝ} {c : ℝ}
    (sym : ∀ r t, B r t=B t r) (balance : ∀ r, ∑ t, B r t=c*b r) (f : R → ℝ) :
    2*(c*quad b f-tableScore B f) = ∑ r, ∑ t, B r t*(f r-f t)^2 := by
  have x : (∑ r, ∑ t, B r t*(f r)^2) = c*quad b f := by
    simp only [← sum_mul,balance,mul_assoc,quad,← mul_sum]
  have y : (∑ r, ∑ t, B r t*(f t)^2) = c*quad b f := by
    rw [sum_comm,← x]
    exact sum_congr rfl fun t _ => sum_congr rfl fun r _ => by rw [sym]
  have e (r t : R) : B r t*(f r-f t)^2=B r t*(f r)^2+B r t*(f t)^2-2*(B r t*f r*f t) := by ring
  simp only [e,sum_sub_distrib,sum_add_distrib,x,y,← mul_sum,tableScore]
  ring

theorem simple_repeat {b : R → ℝ} {B : R → R → ℝ} {c : ℝ}
    (nn : ∀ r t, 0≤B r t) (sym : ∀ r t, B r t=B t r)
    (balance : ∀ r, ∑ t, B r t=c*b r) :
    ConstantTop b B c ↔ Joined B := by
  constructor
  · intro cap f h
    apply cap.2 f
    have e := repeat_form sym balance f
    have k (r t : R) : B r t*(f r-f t)^2=0 := by
      rcases (nn r t).eq_or_lt with z|z
      · rw [← z,zero_mul]
      simp [h r t z]
    simp only [k,sum_const_zero] at e
    linarith
  intro connected
  have m (f : R → ℝ) (r t) : 0≤ B r t*(f r-f t)^2 := mul_nonneg (nn _ _) (sq_nonneg _)
  have z (f : R → ℝ) (r) : 0≤∑ t, B r t*(f r-f t)^2 := sum_nonneg fun t _ => m f r t
  constructor
  · intro f
    have w := sum_nonneg (s:=univ) fun r _ => z f r
    linarith [repeat_form sym balance f]
  intro f eq
  apply connected f
  intro r t e
  have w : (∑ r, ∑ t, B r t*(f r-f t)^2)=0 := by rw [← repeat_form sym balance,eq];ring
  have u := (sum_eq_zero_iff_of_nonneg (fun i _ => z f i)).mp w r (mem_univ _)
  have v := (sum_eq_zero_iff_of_nonneg (fun i _ => m f r i)).mp u t (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp v).resolve_left e.ne'))

omit [Fintype R] in
theorem tag_split (B : R → R → ℝ) (j : R → Bool)
    (same : ∀ r t, 0<B r t → j r=j t) {x y : R} (diff : j x ≠ j y) :
    ¬Joined B := by
  intro h
  have w := h (fun r => if j r then 1 else 0)
    (fun r t u => by rw [same _ _ u]) x y
  cases a : j x <;> cases b : j y <;> simp_all

end
end Suspension
