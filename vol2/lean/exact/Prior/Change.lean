import Sharing

/-! Orthogonal changes up to scale, applied to the last two indices only. -/
namespace Blind
noncomputable section
open Finset

variable {I J : Type} [Fintype I]

abbrev Sq (I : Type) := I → I → ℝ
def dot (x y : I → ℝ) := ∑ i, x i * y i
def mix (B : Sq I) (T : Tri I) : Tri I := fun i j k => dot (B k) (T i j)
def swap (T : Tri I) : Tri I := fun i j k => T i k j
def both (B C : Sq I) (T : Tri I) := swap (mix B (swap (mix C T)))
def pull (B : Sq I) (w : I → ℝ) := fun j => ∑ k, w k * B k j

theorem pull_dot (B : Sq I) (x v : I → ℝ) :
    (∑ k, x k * dot (B k) v) = dot (pull B x) v := by
  simp only [dot,pull,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem ev_mix (B : Sq I) (T : Tri I) (x y w : I → ℝ) :
    ev (mix B T) x y w = ev T x y (pull B w) := by
  simp only [ev,mix,mul_assoc,← mul_sum,pull_dot]
  rfl

theorem ev_swap (T : Tri I) (x y w : I → ℝ) :
    ev (swap T) x y w = ev T x w y := by
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [swap,mul_right_comm]

theorem ev_both (B C : Sq I) (T : Tri I) (x y w : I → ℝ) :
    ev (both B C T) x y w = ev T x (pull B y) (pull C w) := by
  rw [both,ev_swap,ev_mix,ev_swap,ev_mix]

theorem gram_swap (T : Tri I) : gram (swap T) = gram T := by
  ext i j
  rw [gram_eval,gram_eval,sum_comm]
  rfl

theorem swap_grams {T V : Tri I} (h : grams T = grams V) :
    grams (swap T) = grams (swap V) := by
  simp only [grams,Prod.mk.injEq] at h ⊢
  exact ⟨by rw [gram_swap,gram_swap,h.1],h.2.2,h.2.1⟩

theorem last_gram (B : Sq I) (T : Tri I) (a b : I) :
    gram (third (mix B T)) a b = ∑ k, ∑ l, B a k * B b l * gram (third T) k l := by
  simp only [gram_eval,third,mix,dot]
  calc
    _ = ∑ i, ∑ j, ∑ k, ∑ l, B a k * B b l * (T i j k * T i j l) := by
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      rw [sum_mul]
      simp only [mul_sum,mul_left_comm,mul_assoc]
    _ = _ := by
      simp only [mul_sum]
      simp_rw [show ∀ i, (∑ j, ∑ k, ∑ l, B a k * B b l * (T i j k * T i j l)) =
        ∑ k, ∑ j, ∑ l, B a k * B b l * (T i j k * T i j l) from fun i => sum_comm]
      rw [sum_comm]
      apply sum_congr rfl; intro k _
      simp_rw [show ∀ i, (∑ j, ∑ l, B a k * B b l * (T i j k * T i j l)) =
        ∑ l, ∑ j, B a k * B b l * (T i j k * T i j l) from fun i => sum_comm]
      rw [sum_comm]

variable [DecidableEq I]

def Columns (B : Sq I) := ∀ i j, (∑ k, B k i * B k j) = (Fintype.card I : ℝ) * delta i j

theorem column_sum {B : Sq I} (h : Columns B) (v : I → ℝ) (i : I) :
    (∑ k, B k i * dot (B k) v) = (Fintype.card I : ℝ) * v i := by
  unfold Columns at h
  simp only [dot,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp [← sum_mul,h,delta,mul_ite,ite_mul]

theorem orth_dot {B : Sq I} (h : Columns B) (u v : I → ℝ) :
    (∑ k, dot (B k) u * dot (B k) v) = (Fintype.card I : ℝ) * dot u v := by
  calc
    _ = ∑ k, ∑ i, u i * (B k i * dot (B k) v) := by
      apply sum_congr rfl; intro k _
      unfold dot
      rw [sum_mul]
      apply sum_congr rfl; intro i _
      ring
    _ = _ := by rw [sum_comm]; simp only [← mul_sum,column_sum h]; simp only [dot,mul_sum,mul_left_comm]

theorem gram_mix {B : Sq I} (h : Columns B) (T : Tri I) :
    gram (mix B T) = (Fintype.card I : ℝ) • gram T := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, gram_eval,mix,orth_dot h,mul_sum]
  simp only [dot,mul_sum]

theorem mix_grams {B : Sq I} (hB : Columns B) {T V : Tri I} (h : grams T = grams V) :
    grams (mix B T) = grams (mix B V) := by
  simp only [grams,Prod.mk.injEq] at h ⊢
  refine ⟨by rw [gram_mix hB,gram_mix hB,h.1], ?_, ?_⟩
  · change gram (mix B (second T)) = gram (mix B (second V))
    rw [gram_mix hB,gram_mix hB,h.2.1]
  · ext i j
    rw [last_gram,last_gram,h.2.2]

theorem pull_onto {B : Sq I} (h : Columns B) : Function.Surjective (pull B) := by
  intro v
  refine ⟨fun k => dot (B k) v / Fintype.card I, ?_⟩
  funext i
  have : Nonempty I := ⟨i⟩
  have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [pull,div_eq_mul_inv,mul_right_comm _ (Fintype.card I : ℝ)⁻¹,← sum_mul]
  simp_rw [mul_comm (dot (B _) v) (B _ i)]
  rw [column_sum h, mul_comm _ (v i),mul_assoc,mul_inv_cancel₀ hn,mul_one]

theorem both_gets {B C : Sq I} (hB : Columns B) (hC : Columns C) (T : Tri I)
    (J : Type) [DecidableEq J] : Gets (both B C T) J ↔ Gets T J := by
  constructor
  · rintro ⟨X,Y,Z,h⟩
    exact ⟨X, pull B ∘ Y, pull C ∘ Z,fun i j k => (ev_both B C T _ _ _).symm.trans (h i j k)⟩
  · rintro ⟨X,Y,Z,h⟩
    choose Y' hY using fun j => pull_onto hB (Y j)
    choose Z' hZ using fun k => pull_onto hC (Z k)
    exact ⟨X,Y',Z',fun i j k => by rw [ev_both,hY,hZ,h]⟩

end
end Blind
