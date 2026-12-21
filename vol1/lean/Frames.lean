import Change

/-! A pair of real unbiased sign matrices in every order 4^k, k positive. -/
namespace Blind
noncomputable section
open Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

structure Signs (z : I) (B : Sq I) : Prop where
  first : ∀ i, B i z = 1
  sign : ∀ i j, B i j ^ 2 = 1
  cols : Columns B

structure Pair (z : I) (B C : Sq I) : Prop where
  left : Signs z B
  right : Signs z C
  cross : ∀ i j, dot (B i) (C j) ^ 2 = Fintype.card I

def grid (B : Sq I) (C : Sq J) : Sq (I × J) :=
  fun i j => B i.1 j.1 * C i.2 j.2

omit [DecidableEq I] [DecidableEq J] in
theorem double_sum (x y : I → ℝ) (u v : J → ℝ) :
    (∑ p : I × J, x p.1 * u p.2 * (y p.1 * v p.2)) =
      (∑ i, x i * y i) * (∑ j, u j * v j) := by
  rw [Fintype.sum_prod_type,sum_mul]
  simp only [mul_sum,mul_assoc,mul_left_comm]

theorem signs_grid {z : I} {w : J} {B : Sq I} {C : Sq J} (b : Signs z B) (c : Signs w C) :
    Signs (z,w) (grid B C) := by
  refine ⟨by simp [grid,b.first,c.first],by simp [grid,mul_pow,b.sign,c.sign],?_⟩
  rintro ⟨i,j⟩ ⟨k,l⟩
  unfold grid
  rw [double_sum (fun a => B a i) (fun a => B a k) (fun a => C a j) (fun a => C a l),
    b.cols,c.cols]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [delta,hik,hjl]

theorem pair_grid {z : I} {w : J} {B C : Sq I} {D E : Sq J}
    (p : Pair z B C) (q : Pair w D E) : Pair (z,w) (grid B D) (grid C E) := by
  refine ⟨signs_grid p.left q.left, signs_grid p.right q.right, ?_⟩
  rintro ⟨i,j⟩ ⟨k,l⟩
  have eq : dot (grid B D (i,j)) (grid C E (k,l)) = dot (B i) (C k) * dot (D j) (E l) :=
    double_sum (B i) (C k) (D j) (E l)
  rw [eq,mul_pow,p.cross,q.cross,Fintype.card_prod,Nat.cast_mul]

def h4 : Sq (Fin 4) :=
  ![![1,1,1,1],![1,1,-1,-1],![1,-1,1,-1],![1,-1,-1,1]]
def k4 : Sq (Fin 4) := fun i j => if j = 3 then - h4 i j else h4 i j

set_option maxHeartbeats 1200000 in
theorem pair4 : Pair 0 h4 k4 := by
  constructor
  · constructor
    · intro i; fin_cases i <;> norm_num [h4]
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [h4]
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [h4,Fin.sum_univ_succ,delta]
  · constructor
    · intro i; fin_cases i <;> norm_num [k4,h4]
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [k4,h4]
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [k4,h4,Fin.sum_univ_succ,delta]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [dot,k4,h4,Fin.sum_univ_succ]

theorem frames (n : ℕ) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (o : A) (B C : Sq A),
      Fintype.card A = 4^(n+1) ∧ Pair o B C := by
  induction n with
  | zero => exact ⟨Fin 4,inferInstance,inferInstance,0,h4,k4,by simp,pair4⟩
  | succ n ih =>
    obtain ⟨A,f,d,o,B,C,h,p⟩ := ih
    exact ⟨A × Fin 4,inferInstance,inferInstance,(o,0),grid B h4,grid C k4,
      by rw [Fintype.card_prod,h,Fintype.card_fin,pow_succ 4 (n+1)],pair_grid p pair4⟩

end
end Blind
