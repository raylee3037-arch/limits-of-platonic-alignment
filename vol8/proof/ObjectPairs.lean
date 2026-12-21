import Resample
import Targets

/-! The off-diagonal transition really is a switch on the same object.
The only input here is a finite joint law of two records. -/
namespace Relations
noncomputable section
open Finset Align Approx Function
open scoped InnerProductSpace Classical
variable {Ω X Y : Type} [Fintype Ω] {p : Ω → ℝ} {x : Ω → X} {y : Ω → Y}

abbrev linked (p : Ω → ℝ) (x : Ω → X) (y : Ω → Y) :=
  compareSpaces (view p y) (view p x)

theorem linked_inner (z : view p x) (w : view p y) :
    ⟪linked p x y w,z⟫_ℝ = ⟪w.val,z.val⟫_ℝ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right z w.val

theorem linked_dual (p : Ω → ℝ) (x : Ω → X) (y : Ω → Y) :
    Dual (linked p x y) (linked p y x) := by
  intro z w
  rw [real_inner_comm,linked_inner,linked_inner,real_inner_comm]

theorem cross_events (hp : ∀ i, 0<p i) (z : view p x) (w : view p y) :
    ⟪w.val,z.val⟫_ℝ = ∑ i, p i*(atEvent w i*atEvent z i) := by
  rw [← inner_lift hp,lifts hp,lifts hp]

theorem linked_average (hp : ∀ i, 0<p i) (one : ∑ i, p i=1) (w : view p y)
    {q : Ω → ℝ} (d : FactorsThrough q x) :
    ∑ i, p i*(atEvent (linked p x y w) i*q i) =
    ∑ i, p i*(atEvent w i*q i) := by
  let r := ∑ i, p i*q i
  have ez : ∑ i, p i*(q i-r)=0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,one,one_mul,r,sub_self]
  have fz : FactorsThrough (fun i => q i-r) x := fun _ _ h => congrArg (·-r) (d h)
  obtain ⟨z,hz⟩ := lift_factor hp ez fz
  have h := linked_inner z w
  rw [at_inner hp,cross_events hp,hz] at h
  simp only [mul_sub,← mul_assoc,sum_sub_distrib,← sum_mul,at_center hp,zero_mul,sub_zero] at h
  simpa only [mul_assoc] using h

theorem linked_record [Fintype X] (hp : ∀ i, 0<p i) (one : ∑ i, p i=1)
    (hx : Surjective x) (w : view p y) (i : Ω) :
    atEvent (linked p x y w) i=meanOn p x (atEvent w) (x i) := by
  let u := atEvent (linked p x y w)
  let v (a : Ω) := meanOn p x (atEvent w) (x a)
  let q (a : Ω) := u a-v a
  have e : FactorsThrough q x := by
    intro a b h
    simp only [q,u,v,at_factors _ h,h]
  have a : (∑ k, p k*(u k*q k)) = ∑ k, p k*(v k*q k) :=
    (linked_average hp one w e).trans (mean_test hp hx (atEvent w) q e).symm
  have g : (∑ k, p k*(q k)^2) = 0 := by
    simp only [pow_two,show ∀ k, q k*q k = u k*q k-v k*q k from fun k =>
        sub_mul (u k) (v k) (q k),mul_sub,sum_sub_distrib,a,sub_self]
  have b := all_zero (z:=fun k => p k*(q k)^2)
    (fun k => mul_nonneg (hp k).le (sq_nonneg _)) g.le i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp b).resolve_left (hp i).ne'))

theorem posterior_clean_iff [Fintype X] {m : ℕ} (hp : ∀ i, 0<p i)
    (one : ∑ i, p i=1) (hx : Surjective x)
    (u : Frame (view p x) m) (v : Frame (view p y) m) (s : Fin m → ℝ) :
    CrossClean (linked p x y) u v s ↔
      ∀ j i, meanOn p x (atEvent (v j)) (x i)=s j*atEvent (u j) i := by
  have c (j i) : atEvent (s j • u j) i=s j*atEvent (u j) i := by
    simp [atEvent,mul_div_assoc]
  simp only [CrossClean,← linked_record hp one hx,← c]
  constructor
  · intro h j i; rw [h]
  · intro h j
    apply Subtype.ext
    rw [← lifts hp,← lifts hp (s j • _),funext (h j)]

end
end Relations
