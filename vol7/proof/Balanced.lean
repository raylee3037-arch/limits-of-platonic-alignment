import Actions
import Exposure

/-! Sharp private alphabet threshold from a list bound and an isotropic
posterior second moment. A separate lemma composes the two with the
operational support of the actual cyclic port. -/
namespace Suspension
noncomputable section
open Finset
open scoped Classical
variable {U R : Type} [Fintype U] [Fintype R]

def SafeScore (μ : R → ℝ) (p : R → U → ℝ) (s ρ : ℝ) :=
  ∃ z, Below μ p z ∧ s*z<ρ

def Balanced (μ : R → ℝ) (p : R → U → ℝ) (z c : ℝ) :=
  ∀ i j, (Fintype.card U:ℝ) * ∑ r, μ r * p r i * p r j =
      (if i=j then z else 0)+c

theorem energy_expand (μ : R → ℝ) (p : R → U → ℝ) (f : U → ℝ) :
    (Fintype.card U:ℝ)*Energy μ p f =
    ∑ i, ∑ j, ((Fintype.card U:ℝ)*∑ r, μ r * p r i * p r j)*f i*f j := by
  unfold Energy
  simp only [sq,mul_sum,sum_mul]
  rw [show (∑ r, ∑ i, ∑ j, (Fintype.card U:ℝ) *
          (μ r * (p r j * f j * (p r i * f i)))) =
          ∑ i, ∑ j, ∑ r, (Fintype.card U:ℝ) *
          (μ r * (p r j * f j * (p r i * f i))) by
        rw [sum_comm];apply sum_congr rfl;intro i _;rw [sum_comm]]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro r _
  ring

theorem isotropic_energy {μ : R → ℝ} {p : R → U → ℝ} {z c : ℝ}
    (h : Balanced μ p z c) (f : U → ℝ) (mean : ∑ i, f i = 0) :
    (Fintype.card U:ℝ)*Energy μ p f = z * ∑ i, f i^2 := by
  rw [energy_expand,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold Balanced at h
  simp only [h,add_mul,sum_add_distrib,ite_mul,zero_mul,← mul_sum]
  simp [mean,sq,mul_assoc]

theorem safe_lower {μ : R → ℝ} {p : R → U → ℝ} {b : ℕ} {s ρ : ℝ}
    (hn : 1 < (Fintype.card U:ℝ)) (hb : 0<b) (hs : 0<s)
    (hμ : ∀ r, 0 ≤ μ r) (mass : ∑ r, μ r = 1)
    (rows : ∀ r, ∑ u, p r u=1) (k : ∀ r, Few (p r) b) (pass : SafeScore μ p s ρ) :
    s*(Fintype.card U:ℝ) < b*(s+((Fintype.card U:ℝ)-1)*ρ) := by
  obtain ⟨z,cz,hz⟩ := pass
  have a := list_bound (by linarith) hμ mass rows k cz
  have t : 0 < (b:ℝ)*(Fintype.card U-1:ℝ) := by exact mul_pos (by positivity) (by linarith)
  have a' := mul_le_mul_of_nonneg_left a hs.le
  have z' := mul_lt_mul_of_pos_left hz t
  linear_combination a' + z'

theorem balanced_safe_iff {μ : R → ℝ} {p : R → U → ℝ} {b : ℕ} {s ρ z c : ℝ}
    (hn : 1 < (Fintype.card U:ℝ)) (hb : 0<b) (hs : 0<s)
    (hμ : ∀ r, 0 ≤ μ r) (mass : ∑ r, μ r = 1)
    (rows : ∀ r, ∑ u, p r u=1) (k : ∀ r, Few (p r) b)
    (mom : Balanced μ p z c)
    (eq : (Fintype.card U:ℝ)=b*(1+((Fintype.card U:ℝ)-1)*z)) :
    SafeScore μ p s ρ ↔ s*(Fintype.card U:ℝ) < b*(s+((Fintype.card U:ℝ)-1)*ρ) := by
  refine ⟨safe_lower hn hb hs hμ mass rows k,fun e => ⟨z,?_,?_⟩⟩
  · exact fun f t => le_of_eq (isotropic_energy mom f t)
  · have t : 0 < (b:ℝ)*(Fintype.card U-1:ℝ) := by exact mul_pos (by positivity) (by linarith)
    apply lt_of_mul_lt_mul_left _ t.le
    linear_combination e - s * eq

section Physical
variable {G A B : Type} [AddGroup G] [Fintype G] [Fintype A] [Fintype B]
  {L : ℕ} {δ : G} {s ρ : ℝ}

theorem carry_bill (hl : 1 < L) (step : δ ≠ 0) (hb : 0 < Fintype.card B) (hs : 0<s)
    (route : ExactRoute (readPort δ (L:=L)) A B)
    (μ : R → ℝ) (p : R → Fin L → ℝ) (shown : R → A)
    (hμ : ∀ r, 0 ≤ μ r) (mass : ∑ r, μ r = 1) (rows : ∀ r, ∑ u, p r u=1)
    (h : ∀ r u, p r u ≠ 0 → ∃ (x : G × Fin L) (b : B), x.2 = u ∧ route.live x (shown r,b))
    (pass : SafeScore μ p s ρ) :
    Fintype.card G * L ≤ Fintype.card A * Fintype.card B ∧
    s*L < (Fintype.card B:ℝ)*(s+((L:ℝ)-1)*ρ) := by
  have hl0 : 0<L := by omega
  have few := fun r => few_from_route route (carry_injective hl0 step) Prod.snd
    (shown r) (p r) (h r)
  refine ⟨carry_states hl0 step route,?_⟩
  have hn : 1 < (Fintype.card (Fin L):ℝ) := by rw [Fintype.card_fin];exact_mod_cast hl
  simpa only [Fintype.card_fin] using safe_lower hn hb hs hμ mass rows few pass
end Physical

end
end Suspension
