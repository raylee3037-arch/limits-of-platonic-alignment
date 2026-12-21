import TupleBound
import Mathlib.Data.Fintype.EquivFin
/-! Greedy doubling of a test family. When N settings including the
constant may survive, 2^k N < 2^d forces k+1 complete bits. We keep
the family as an enumeration to avoid a separate dimension API. -/
namespace Suspension
noncomputable section
open Finset
open scoped Classical
variable {d k : ℕ} {G : Type} [Fintype G]
def flipWord (x y : Bits d) : Bits d := fun i => (x i) ^^ (y i)

theorem undo_flip (x y : Bits d) : flipWord (flipWord x y) y=x := by
  funext i
  unfold flipWord
  cases x i <;> cases y i <;> rfl

theorem flip_factor (u v x : Bits d) :
    contrast (flipWord u v) x=contrast u x*contrast v x := by
  unfold contrast
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  unfold flipWord
  cases u j <;> cases v j <;> cases x j <;> norm_num [signAt]

theorem avoid_translate {n : ℕ} (f : Fin n → Bits d) (S : Finset (Bits d))
    (h : n*S.card<2^d) :
    ∃ v : Bits d, ∀ i, flipWord v (f i)∉S := by
  let T := (univ ×ˢ S).image (fun t : Fin n × Bits d => flipWord t.2 (f t.1))
  have m : T.card< Fintype.card (Bits d) := by
    apply lt_of_le_of_lt card_image_le
    rwa [card_product,card_univ,Fintype.card_fin,bits_count]
  have s : ∃ v, v∉T := by
    by_contra! k
    exact m.not_ge (by simpa using card_le_card (show univ⊆T from fun i _ => k i))
  obtain ⟨v,hv⟩ := s
  refine ⟨v,fun i t => hv ?_⟩
  exact mem_image.mpr ⟨(i,flipWord v (f i)),mem_product.mpr ⟨mem_univ _,t⟩,
    undo_flip v (f i)⟩

def tensorSign (u : Bits d) (x : G → Bits d) := ∏ g, contrast u (x g)
def testKernel (u : Bits d) (x y : G → Bits d) := tensorSign u x*tensorSign u y

theorem test_sq (v : Bits d) (x y : G → Bits d) : (testKernel v x y)^2=1 := by
  simp only [testKernel,tensorSign,mul_pow,← prod_pow,contrast_sq,prod_const_one,one_mul]

theorem test_double (v u : Bits d) (x y : G → Bits d) :
    testKernel (flipWord v u) x y=testKernel v x y*testKernel u x y := by
  simp only [testKernel,tensorSign,flip_factor,prod_mul_distrib]
  ring

theorem test_diagonal (v : Bits d) (x : G → Bits d) : testKernel v x x=1 := by
  rw [testKernel,←sq]
  simp [tensorSign,←prod_pow,contrast_sq]

def testTotal (q : G → Bits d → ℝ) (m : Bits d) (x : G → Bits d) :=
  (∏ g, signal (q g) m)*tensorSign m x

theorem double_tests (q : G → Bits d → ℝ) (prob : ∀ g, ∑ x, q g x=1)
    (S : Finset (Bits d)) (gone : ∀ m, m∉S → ∃ g, signal (q g) m=0)
    (k : ℕ) (room : ∀ j<k, 2^j*S.card<2^d) :
    ∃ f : Fin (2^k) → Bits d,
      (∀ x y : G → Bits d, 0≤∑ i, testKernel (f i) x y) ∧
      (∀ x, (∑ i, testTotal q (f i) x)=1) := by
  induction k with
  | zero =>
    refine ⟨fun _ => flatWord d,fun x y => ?_,fun x => ?_⟩
    · simp [testKernel,tensorSign,contrast,flatWord,signAt]
    simp only [testTotal,flat_signal (prob _),prod_const_one,one_mul]
    simp [tensorSign,contrast,flatWord,signAt]
  | succ k ih =>
    obtain ⟨f,h,z⟩ := ih (fun j hj => room j (by omega))
    obtain ⟨v,hv⟩ := avoid_translate f S (room k (by omega))
    let e : Fin (2^(k+1)) ≃ Fin (2^k) × Bool :=
      Fintype.equivOfCardEq (by simp [pow_succ])
    let g := fun t : Fin (2^k) × Bool => if t.2 then flipWord v (f t.1) else f t.1
    refine ⟨fun i => g (e i),fun x y => ?_,fun x => ?_⟩
    · rw [Equiv.sum_comp e (fun t => testKernel (g t) x y),Fintype.sum_prod_type]
      simp only [Fintype.sum_bool,g,ite_true,Bool.false_eq_true,ite_false,test_double,
        sum_add_distrib,←mul_sum]
      have a : 0≤testKernel v x y+1 := by nlinarith [test_sq v x y]
      simpa [add_mul] using mul_nonneg a (h x y)
    have t (i) : testTotal q (flipWord v (f i)) x=0 := by
      obtain ⟨j,jh⟩ := gone _ (hv i)
      unfold testTotal
      rw [prod_eq_zero (mem_univ j) jh,zero_mul]
    rw [Equiv.sum_comp e (fun t => testTotal q (g t) x),Fintype.sum_prod_type]
    simpa [g,t] using z x
end
end Suspension
