import Observable
import Coordinate
import Mixture

/-! A common source, recoverability and minimal state count are distinct.
The two views are conditionally independent given a uniform hidden variable.
After any positive amount of corruption below one, every state has positive
probability for every observed pair, even in a minimal product explanation. -/
namespace Align
noncomputable section
open Finset Blind
open scoped Matrix

variable {I C : Type} [Fintype I] [Fintype C]

/-- The complete joint law, written as a finite mixture of product laws. -/
structure Explains (T : Tri I) (w : C → ℝ) (r : C → I → ℝ) (s : C → (I × I) → ℝ) :
    Prop where
  prior : Weights w
  left : ∀ c, Weights (r c)
  right : ∀ c, Weights (s c)
  law : ∀ a b, prob T (a,b) = ∑ c, w c * r c a * s c b

variable [DecidableEq I]

/-- The parameter is the retention factor, so the kernels multiply along a chain. -/
def retain (I : Type) [Fintype I] [DecidableEq I] (t : ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => t * delta i j + (1-t)/Fintype.card I

theorem retain_one (I : Type) [Fintype I] [DecidableEq I] :
    retain I 1 = (1 : Matrix I I ℝ) := by
  ext i j
  simp [retain,delta,Matrix.one_apply]

theorem retain_symm (t : ℝ) (i j : I) : retain I t i j = retain I t j i := by
  simp [retain,delta,eq_comm]

variable [Nonempty I]

theorem retain_mul (s t : ℝ) :
    retain I s * retain I t = retain I (s*t) := by
  have hd : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  ext i j
  rw [Matrix.mul_apply]
  have e (k : I) :
      retain I s i k * retain I t k j =
        s*t*(delta i k * delta j k) + s*((1-t)/Fintype.card I)*delta i k +
        t*((1-s)/Fintype.card I)*delta j k + ((1-s)/Fintype.card I)*((1-t)/Fintype.card I) := by
    rw [retain_symm t k j]
    simp only [retain,Matrix.of_apply]
    ring
  simp only [e,sum_add_distrib,← mul_sum,delta_sum,delta_dot,mul_one,sum_const,card_univ,
    nsmul_eq_mul]
  simp only [retain,Matrix.of_apply]
  field_simp
  ring

theorem retain_rank {t : ℝ} (ht : t ≠ 0) :
    (retain I t).rank = Fintype.card I := by
  apply le_antisymm (Matrix.rank_le_card_width _)
  have h := Matrix.rank_mul_le_left (retain I t) (retain I t⁻¹)
  rw [retain_mul,mul_inv_cancel₀ ht,retain_one,Matrix.rank_one] at h
  exact h

theorem retain_weights {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (c : I) :
    Weights (retain I t c) := by
  have hd : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ht (by unfold delta; split <;> norm_num))
      (div_nonneg (sub_nonneg.mpr ht') (Nat.cast_nonneg _))
  · simp only [retain,Matrix.of_apply,sum_add_distrib,← mul_sum,delta_sum,sum_const,
      card_univ,nsmul_eq_mul,mul_one]
    field_simp
    ring

def coded (L : I → I → I) (t : ℝ) (c : I) (b : I × I) :=
  unif I b.1 * retain I t c (L b.1 b.2)

theorem coded_weights {L : I → I → I} (l : Latin L) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (c : I) : Weights (coded L t c) := by
  have h := retain_weights ht ht' c
  constructor
  · intro b
    exact mul_nonneg (unif_pos _).le (h.pos _)
  · rw [Fintype.sum_prod_type]
    simp only [coded,← mul_sum,latin_row l _ (retain I t c),h.total,mul_one,unif_one]

variable {L : I → I → I} {S : Matrix I I ℝ} {ε : ℝ}

theorem noisy_explanation (l : Latin L) (h : Conference S) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) :
    Explains (cube L (turn S ε)) (unif I)
      (retain I (Real.sqrt (1-ε))) (coded L (Real.sqrt (1-ε))) := by
  let t := Real.sqrt (1-ε)
  have t0 : 0 ≤ t := Real.sqrt_nonneg _
  have t2 : t*t = 1-ε := by rw [← sq]; exact Real.sq_sqrt (sub_nonneg.mpr h₁)
  have t1 : t ≤ 1 := by nlinarith
  refine ⟨⟨fun i => (unif_pos i).le,unif_one I⟩,retain_weights t0 t1,
    coded_weights l t0 t1,?_⟩
  intro a b
  let z := L b.1 b.2
  have e : (∑ c, retain I t a c * retain I t c z) = retain I (1-ε) a z := by
    rw [← Matrix.mul_apply,retain_mul,t2]
  calc
    _ = unif (I × I) b * retain I (1-ε) a z := by
      simp only [prob,cube,turn_sq h h₀ h₁,retain,Matrix.of_apply,z]
      ring
    _ = _ := by
      rw [← e,mul_sum]
      apply sum_congr rfl
      intro c _
      change unif (I × I) b * (retain I t a c * retain I t c z) =
        unif I c * retain I t c a * (unif I b.1 * retain I t c z)
      rw [retain_symm t a c]
      simp only [unif,Fintype.card_prod,Nat.cast_mul,div_eq_mul_inv,mul_inv]
      ring

theorem minimum_states (l : Latin L) (h : Conference S) (h₀ : 0 ≤ ε) (h₁ : ε < 1)
    {w : C → ℝ} {r : C → I → ℝ} {s : C → (I × I) → ℝ}
    (e : Explains (cube L (turn S ε)) w r s) : Fintype.card I ≤ Fintype.card C := by
  obtain ⟨j⟩ := ‹Nonempty I›
  choose k hk using fun b => (l.row j).surjective b
  let A : Matrix I C ℝ := Matrix.of (fun a c => w c * r c a)
  let B : Matrix C I ℝ := Matrix.of (fun c b => s c (j,k b) * Fintype.card (I × I))
  have hd : (Fintype.card (I × I) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have eq : A * B = retain I (1-ε) := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [A,B,Matrix.of_apply,← mul_assoc,← sum_mul,← e.law]
    simp only [prob,unif,cube,turn_sq h h₀ h₁.le,hk,retain,Matrix.of_apply]
    rw [show (1:ℝ)-(1-ε) = ε by ring]
    field_simp
  have u := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
  rw [eq,retain_rank (sub_pos.mpr h₁).ne'] at u
  exact u

theorem positive_emissions (L : I → I → I) (h₀ : 0 < ε) (h₁ : ε ≤ 1) (c a : I)
    (b : I × I) :
    0 < unif I c * retain I (Real.sqrt (1-ε)) c a * coded L (Real.sqrt (1-ε)) c b := by
  let t := Real.sqrt (1-ε)
  have t0 : 0 ≤ t := Real.sqrt_nonneg _
  have t2 : t^2 = 1-ε := Real.sq_sqrt (sub_nonneg.mpr h₁)
  have t1 : t < 1 := by nlinarith
  have hx (i : I) : 0 < retain I t c i := by
    have hd : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    exact add_pos_of_nonneg_of_pos (mul_nonneg t0 (by unfold delta; split <;> norm_num))
      (div_pos (sub_pos.mpr t1) hd)
  exact mul_pos (mul_pos (unif_pos c) (hx a)) (mul_pos (unif_pos b.1) (hx _))

end
end Align
