import Information
/-! A dimension-free distance certificate for three independent legs.
Orthogonal projections are encoded by real column Gram identities.
P, Q and R keep the subspaces orthogonal to the three slice families. -/
namespace Recall
noncomputable section
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

def eye3 (i j : I) : ℝ := if i=j then 1 else 0
def complement3 (P : I → I → ℝ) (i j : I) := eye3 i j - P i j

def prodGram (P Q R : I → I → ℝ) := ∑ i, ∑ j, P i j * Q i j * R i j
def projected (P Q R : I → I → ℝ) (a b c : I) := ∑ i, P a i*Q b i*R c i
def diag3 (a b c : I) : ℝ := eye3 a b * eye3 a c

structure OrthoKeep (P : I → I → ℝ) : Prop where
  gram : ∀ i j, (∑ a, P a i * P a j) = P i j
  rest : ∀ i j, (∑ a, complement3 P a i * complement3 P a j) = complement3 P i j

omit [DecidableEq I] in
theorem projected_energy {P Q R : I → I → ℝ}
    (p : ∀ i j, ∑ a, P a i * P a j = P i j)
    (q : ∀ i j, ∑ a, Q a i * Q a j = Q i j)
    (r : ∀ i j, ∑ a, R a i * R a j = R i j) :
    (∑ a, ∑ b, ∑ c, (projected P Q R a b c)^2) = prodGram P Q R := by
  have h (a b c i j : I) : P a i * Q b i * R c i * (P a j * Q b j * R c j) =
      P a i * P a j * (Q b i * Q b j) * (R c i * R c j) := by ring
  have one (a b : I) : (∑ c, (projected P Q R a b c)^2) =
      ∑ i, ∑ j, P a i * P a j * (Q b i * Q b j) * R i j := by
    simp only [projected,sq,sum_mul_sum,h]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    simp only [← mul_sum,r]
  have two (a : I) : (∑ b, ∑ i, ∑ j, P a i * P a j * (Q b i * Q b j) * R i j) =
      ∑ i, ∑ j, P a i * P a j * Q i j * R i j := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    simp only [← sum_mul,← mul_sum,q]
  simp only [one,two,prodGram]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [← sum_mul,p]

omit [DecidableEq I] in
theorem gram_nonneg {P Q R : I → I → ℝ}
    (p : ∀ i j, ∑ a, P a i * P a j = P i j)
    (q : ∀ i j, ∑ a, Q a i * Q a j = Q i j)
    (r : ∀ i j, ∑ a, R a i * R a j = R i j) :
    0 ≤ prodGram P Q R := by
  rw [← projected_energy p q r]
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)))

theorem gram_eye (i j : I) : ∑ a, eye3 a i * eye3 a j = eye3 i j := by
  simp [eye3,eq_comm]

def missing (P : I → I → ℝ) := ∑ i, complement3 P i i

theorem drop_first {P Q R : I → I → ℝ} (p : OrthoKeep P) (q : OrthoKeep Q)
    (r : OrthoKeep R) :
    (Fintype.card I:ℝ) - missing P - missing Q - missing R ≤ prodGram P Q R := by
  have z := gram_nonneg p.rest q.rest gram_eye
  have u := gram_nonneg p.rest q.gram r.rest
  have v := gram_nonneg gram_eye q.rest r.rest
  have decomp (i j : I) : P i j * Q i j * R i j =
      eye3 i j * eye3 i j * eye3 i j -
      complement3 P i j * eye3 i j * eye3 i j -
      eye3 i j * complement3 Q i j * eye3 i j -
      eye3 i j * eye3 i j * complement3 R i j +
      complement3 P i j * complement3 Q i j * eye3 i j +
      complement3 P i j * Q i j * complement3 R i j +
      eye3 i j * complement3 Q i j * complement3 R i j := by
    unfold complement3; ring
  have e : prodGram P Q R =
      prodGram eye3 eye3 (eye3 (I:=I)) -
      prodGram (complement3 P) eye3 eye3 - prodGram eye3 (complement3 Q) eye3 -
      prodGram eye3 eye3 (complement3 R) +
      prodGram (complement3 P) (complement3 Q) eye3 +
      prodGram (complement3 P) Q (complement3 R) +
      prodGram eye3 (complement3 Q) (complement3 R) := by
    simp only [prodGram, decomp, sum_add_distrib, sum_sub_distrib]
  have a : prodGram eye3 eye3 (eye3 (I:=I)) = (Fintype.card I:ℝ) := by
    simp [prodGram,eye3]
  have b : prodGram (complement3 P) eye3 eye3 = missing P := by
    simp [prodGram,eye3,missing,mul_ite]
  have c : prodGram eye3 (complement3 Q) eye3 = missing Q := by
    simp [prodGram,eye3,missing,mul_ite,ite_mul]
  have d : prodGram eye3 eye3 (complement3 R) = missing R := by
    simp [prodGram,eye3,missing,ite_mul]
  rw [a,b,c,d] at e
  linarith only [e,z,u,v]

def tProd (T Z : I → I → I → ℝ) := ∑ a, ∑ b, ∑ c, T a b c * Z a b c

theorem diag_dot (P Q R : I → I → ℝ) :
    tProd (projected P Q R) diag3 = prodGram P Q R := by
  simp [tProd,diag3,eye3,mul_ite,projected,prodGram]

def sqError (Z : I → I → I → ℝ) :=
  ∑ a, ∑ b, ∑ c, (diag3 a b c - Z a b c)^2

theorem distance_floor {P Q R : I → I → ℝ} (p : OrthoKeep P) (q : OrthoKeep Q)
    (r : OrthoKeep R) (Z : I → I → I → ℝ)
    (kill : tProd (projected P Q R) Z = 0) :
    (Fintype.card I:ℝ) - (missing P + missing Q + missing R) ≤ sqError Z := by
  let T := projected P Q R
  have norm : (∑ a, ∑ b, ∑ c, (T a b c)^2) = prodGram P Q R :=
    projected_energy p.gram q.gram r.gram
  have low : 2 * tProd T diag3 - 2 * tProd T Z - (∑ a, ∑ b, ∑ c, (T a b c)^2) ≤
      sqError Z := by
    unfold tProd sqError
    simp only [mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro a _
    apply sum_le_sum
    intro b _
    apply sum_le_sum
    intro c _
    nlinarith only [sq_nonneg (diag3 a b c - Z a b c - T a b c)]
  rw [norm] at low
  unfold T at low
  rw [diag_dot,kill] at low
  linarith only [low,drop_first p q r]

omit [DecidableEq I] in
theorem killed_by_products (P Q R : I → I → ℝ) (Z : I → I → I → ℝ)
    (kill : ∀ i, ∑ a, ∑ b, ∑ c, (P a i * Q b i * R c i) * Z a b c = 0) :
    tProd (projected P Q R) Z = 0 := by
  simp only [tProd,projected,sum_mul]
  conv_lhs =>
    arg 2
    ext a
    arg 2
    ext b
    rw [sum_comm]
  conv_lhs =>
    arg 2
    ext a
    rw [sum_comm]
  rw [sum_comm]
  simp only [kill,sum_const_zero]

theorem relative_slice_bound {P Q R : I → I → ℝ} (p : OrthoKeep P) (q : OrthoKeep Q)
    (r : OrthoKeep R) (Z : I → I → I → ℝ) {ε s : ℝ}
    (kill : ∀ i, ∑ a, ∑ b, ∑ c, (P a i * Q b i * R c i) * Z a b c = 0)
    (ranks : missing P + missing Q + missing R ≤ s)
    (tolerance : sqError Z ≤ (Fintype.card I:ℝ)*ε^2) :
    (Fintype.card I:ℝ)*(1-ε^2) ≤ s := by
  have k := killed_by_products P Q R Z kill
  linarith only [ranks,tolerance,distance_floor p q r Z k]

end
end Recall
