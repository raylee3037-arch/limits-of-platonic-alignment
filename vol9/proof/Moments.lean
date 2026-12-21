import Information

/-! Local stochastic writing and the distinction between a diagonal moment
and a pointwise echo. The writing lemma makes all gains small at once. -/
namespace Recall
noncomputable section
open Finset
variable {A B C M I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype M] [Fintype I]

def tri (P : A → B → C → ℝ) (f : A → ℝ) (g : B → ℝ) (h : C → ℝ) :=
  ∑ a, ∑ b, ∑ c, P a b c * f a * g b * h c

def induced (P : A → B → C → ℝ) (K : A → M → ℝ) (m : M) (b : B) (c : C) :=
  ∑ a, K a m * P a b c

theorem moment_after_writing (P : A → B → C → ℝ) (K : A → M → ℝ)
    (f : M → ℝ) (g : B → ℝ) (h : C → ℝ) :
    tri (induced P K) f g h = tri P (fun a => ∑ m, K a m * f m) g h := by
  have e (a : A) (m : M) (b : B) (c : C) :
      K a m * P a b c * f m * g b * h c = P a b c * (K a m * f m) * g b * h c := by ring
  unfold tri induced
  simp only [sum_mul,mul_sum,e]
  conv_lhs =>
    arg 2
    ext m
    arg 2
    ext b
    rw [sum_comm]
  conv_lhs =>
    arg 2
    ext m
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]

def attenuate (π : M → ℝ) (z : I → M → ℝ) (f : I → A → ℝ)
    (t : ℝ) (a : A) (m : M) :=
  π m * (1 + t * ∑ i, f i a * z i m)

omit [Fintype A] in
theorem attenuate_rows (π : M → ℝ) (z : I → M → ℝ) (f : I → A → ℝ)
    (t : ℝ) (norm : ∑ m, π m = 1) (hz : ∀ i, ∑ m, π m * z i m = 0)
    (a : A) : ∑ m, attenuate π z f t a m = 1 := by
  have zsum (i : I) : ∑ m, π m * (t * (f i a * z i m)) = 0 := by
    simp_rw [show ∀ m, π m * (t * (f i a * z i m)) = (t*f i a) * (π m*z i m) from
      fun m => by ring,← mul_sum,hz,mul_zero]
  simp only [attenuate,mul_add,mul_one,mul_sum,sum_add_distrib,norm]
  rw [sum_comm]
  simp [zsum]

omit [Fintype M] in
theorem attenuate_law (p : A → ℝ) (π : M → ℝ) (z : I → M → ℝ)
    (f : I → A → ℝ) (t : ℝ) (norm : ∑ a, p a = 1)
    (hf : ∀ i, ∑ a, p a * f i a = 0)
    (m : M) : ∑ a, p a * attenuate π z f t a m = π m := by
  have zsum (i : I) : ∑ a, p a * (π m * (t * (f i a * z i m))) = 0 := by
    simp_rw [show ∀ a, p a * (π m * (t * (f i a * z i m))) =
      (π m*t*z i m) * (p a*f i a) from fun a => by ring,← mul_sum,hf,mul_zero]
  simp only [attenuate,mul_add,mul_one,mul_sum,sum_add_distrib]
  rw [← sum_mul,norm,sum_comm]
  simp [zsum]

omit [Fintype A] in
theorem attenuate_reads [DecidableEq I] (π : M → ℝ) (z : I → M → ℝ)
    (f : I → A → ℝ) (t : ℝ)
    (hz : ∀ i, ∑ m, π m * z i m = 0)
    (orth : ∀ i j, ∑ m, π m * z i m * z j m = if i=j then 1 else 0)
    (a : A) (j : I) : ∑ m, attenuate π z f t a m * z j m = t*f j a := by
  have zsum (i : I) : ∑ m, π m * (t * (f i a * z i m)) * z j m =
      (t*f i a)*(if i=j then 1 else 0) := by
    simp_rw [show ∀ m, π m * (t * (f i a * z i m)) * z j m =
      (t*f i a) * (π m*z i m*z j m) from fun m => by ring,← mul_sum,orth]
  simp only [attenuate,mul_add,add_mul,mul_one,mul_sum,sum_mul,sum_add_distrib,hz,zero_add]
  rw [sum_comm]
  simp [zsum]

theorem attenuated_moment [DecidableEq I] (P : A → B → C → ℝ)
    (π : M → ℝ) (z : I → M → ℝ) (f : I → A → ℝ) (g : B → ℝ) (h : C → ℝ)
    (t : ℝ) (hz : ∀ i, ∑ m, π m * z i m = 0)
    (orth : ∀ i j, ∑ m, π m * z i m * z j m = if i=j then 1 else 0)
    (j : I) : tri (induced P (attenuate π z f t)) (z j) g h = t * tri P (f j) g h := by
  rw [moment_after_writing]
  simp only [attenuate_reads π z f t hz orth,tri,mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  exact sum_congr rfl (fun c _ => by ring)

theorem prediction_cost (p f g : A → ℝ) (t c : ℝ)
    (unit : ∑ a, p a * (f a)^2=1)
    (norm : ∑ a, p a * (g a)^2=1)
    (gain : ∑ a, p a * f a * g a=c) :
    (∑ a, p a*(f a-t*g a)^2) = 1-c^2+(t-c)^2 := by
  have e (a : A) : p a*(f a-t*g a)^2 =
      p a*(f a)^2 - (2*t)*(p a*f a*g a) + t^2*(p a*(g a)^2) := by ring
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,norm,unit,gain]
  ring

theorem orthogonal_echo (x y : I → ℝ) (s : I → ℝ)
    (sign : ∀ i, s i ^ 2 = 1) :
    ∑ i, (s i*x i)*(s i*y i) = ∑ i, x i*y i := by
  apply sum_congr rfl
  intro i _
  rw [mul_mul_mul_comm,← sq,sign,one_mul]

end
end Recall
