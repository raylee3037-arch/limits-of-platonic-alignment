import ObjectPairs

/-! A pair on the current class is resampled at that class, while a
switch pairs the two records of the same object. Work with actual
event probabilities and squared errors, including biased predictions. -/
namespace Relations
noncomputable section
open Finset Approx Align Function
open scoped InnerProductSpace Classical

variable {Ω X Y A : Type} [Fintype Ω] [Fintype A] {p : Ω → ℝ} {x : Ω → X}
    {y : Ω → Y} {l : Ω → A} {m : ℕ}

def onClass (p : Ω → ℝ) (l : Ω → A) (q f : Ω → ℝ) :=
  ∑ i, p i * meanOn p l (fun k => (q i - f k)^2) (l i)

def onObject (p : Ω → ℝ) (q g : Ω → ℝ) :=
  ∑ i, p i*(q i-g i)^2

omit [Fintype A] in
theorem fiber_error (hp : ∀ i, 0<p i) (hl : Surjective l) (q : ℝ) (f : Ω → ℝ) (a : A) :
    meanOn p l (fun k => (q - f k)^2) a =
      q^2-2*meanOn p l f a*q+meanOn p l (fun k => (f k)^2) a := by
  unfold meanOn
  have h i : p i*(q-f i)^2=q^2*p i-2*q*(p i*f i)+p i*(f i)^2 := by ring
  simp only [h,sum_add_distrib,sum_sub_distrib,← mul_sum,add_div,sub_div]
  rw [show (∑ i with l i=a, p i)=Align.mass p l a by rfl,
    mul_div_cancel_right₀ _ (mass_pos hp hl _).ne']
  ring

theorem unit_event (hp : ∀ i, 0<p i) {w : view p x} (h : ‖w‖=1) :
    ∑ i, p i*(atEvent w i)^2=1 := by
  simp only [pow_two,← at_inner hp,real_inner_self_eq_norm_sq,h,one_mul]

variable [Nonempty Ω]

theorem onClass_expand (hp : ∀ i, 0<p i) (hl : Surjective l) (sz : Fintype.card A=m+1)
    (read : FactorsThrough l x) {u : Frame (view p x) m} (hu : Orthonormal ℝ u)
    (known : FactorsThrough (signal u) l) (q : Ω → ℝ) {f : view p x} (hf : ‖f‖=1) :
    onClass p l q (atEvent f) = 1-utility (proj u f) q := by
  have h := mean_total hp hl (fun k => (atEvent f k)^2)
  rw [unit_event hp hf] at h
  simp only [onClass,fiber_error hp hl,class_proj hp hl sz read hu known,mul_add,mul_sub,
    sum_add_distrib,sum_sub_distrib,h,utility]
  ring

omit [Nonempty Ω] in
theorem onObject_expand (hp : ∀ i, 0<p i) (one : ∑ i, p i=1)
    {q : Ω → ℝ} (rq : FactorsThrough q x) {g : view p y} (hg : ‖g‖=1) :
    onObject p q (atEvent g)=1-utility (linked p x y g) q := by
  have sq i : p i*(q i-atEvent g i)^2 =
      p i*(q i)^2-2*(p i*(atEvent g i*q i))+p i*(atEvent g i)^2 := by ring
  have sw i : p i * (2*atEvent (linked p x y g) i*q i - q i^2) =
      2*(p i*(atEvent (linked p x y g) i*q i))-p i*q i^2 := by ring
  simp only [onObject,sq,sum_add_distrib,sum_sub_distrib,← mul_sum,
    unit_event hp hg,utility,sw,linked_average hp one g rq]
  ring

theorem event_loss (hp : ∀ i, 0<p i) (one : ∑ i, p i=1) {a b : ℝ} (ab : a+b=1)
    (hl : Surjective l) (sz : Fintype.card A=m+1) (read : FactorsThrough l x)
    {u : Frame (view p x) m} (hu : Orthonormal ℝ u) (known : FactorsThrough (signal u) l)
    {q : Ω → ℝ} (rq : FactorsThrough q x) {f : view p x} {g : view p y}
    (hf : ‖f‖=1) (hg : ‖g‖=1) :
    a*onClass p l q (atEvent f)+b*onObject p q (atEvent g) =
      1-utility (nextCue u (linked p x y) a b f g) q := by
  have e (i) : atEvent (nextCue u (linked p x y) a b f g) i =
      a*atEvent (proj u f) i+b*atEvent (linked p x y g) i := by
    simp [atEvent,nextCue,add_div,mul_div_assoc]
  have d : utility (nextCue u (linked p x y) a b f g) q =
      a*utility (proj u f) q + b*utility (linked p x y g) q := by
    rw [utility,utility,utility,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [e]
    linear_combination p i * (q i)^2 * ab
  rw [onClass_expand hp hl sz read hu known q hf,onObject_expand hp one rq hg,d]
  linarith

end
end Relations
