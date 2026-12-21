import Information

/-! Executable flow ratios and the exact chain rule. p is the mass before a
choice and the next row is unnormalised. Fallback is used only off support. -/
namespace Release
noncomputable section
open Finset Real
variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X]

def chooseMass (p : ℝ) (m q : I → ℝ) (i : I) :=
  if 0 < p then m i / p else q i

theorem branch_valid (p : ℝ) (m q : I → ℝ)
    (hm : ∀ i, 0 ≤ m i) (hq : ∀ i, 0 ≤ q i) (tree : ∑ i, m i = p)
    (total : ∑ i, q i = 1) :
    (∀ i, 0 ≤ chooseMass p m q i) ∧
    (∑ i, chooseMass p m q i) = 1 ∧
    (∀ i, p * chooseMass p m q i = m i) := by
  by_cases h : 0 < p
  · simp only [chooseMass,h,ite_true]
    refine ⟨fun i => div_nonneg (hm i) h.le, ?_, fun i => mul_div_cancel₀ _ h.ne'⟩
    simp only [div_eq_mul_inv,← sum_mul,tree,mul_inv_cancel₀ h.ne']
  · have hp : p = 0 := le_antisymm (le_of_not_gt h)
      (tree ▸ (sum_nonneg (s:=univ) (fun i _ => hm i)))
    have hi (i : I) : m i = 0 := le_antisymm
      ((single_le_sum (f:=m) (fun j _ => hm j) (mem_univ i)).trans (by rw [tree,hp])) (hm i)
    simp only [chooseMass,h,ite_false]
    exact ⟨hq,total,fun i => by rw [hp,hi,zero_mul]⟩

omit [Fintype X] in
theorem bayes_source (p : X → ℝ) (a : I → ℝ) (v : I → X → ℝ) (q : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hv : ∀ i x, 0 ≤ v i x)
    (hq : ∀ i, 0 ≤ q i) (tq : ∑ i, q i = 1)
    (mixture : ∀ x, ∑ i, a i*v i x=p x) :
    ∃ K : X → I → ℝ, (∀ x i, 0 ≤ K x i) ∧ (∀ x, ∑ i, K x i=1) ∧
    (∀ x i, p x*K x i = a i*v i x) := by
  have h (x : X) := branch_valid (p x) (fun i => a i * v i x) q
    (fun i => mul_nonneg (ha i) (hv i x)) hq (mixture x) tq
  exact ⟨_,fun x => (h x).1, fun x => (h x).2.1, fun x => (h x).2.2⟩

theorem hidden_row (p : I → ℝ) (a : I → J → ℝ) (K : I → ℝ)
    (legal : ∀ i, ∑ j, a i j = K i) :
    (∑ j, ∑ i, p i*a i j) = ∑ i, p i*K i := by
  rw [sum_comm]; simp only [← mul_sum,legal]

theorem conditional_information (u : I → ℝ) (v : I → X → ℝ) (p : X → ℝ)
    (mix : ∀ x, ∑ i, u i*v i x = p x) :
    ent p - ∑ i, u i*ent (v i) =
      ∑ i, u i*(∑ x, v i x*(log (v i x)-log (p x))) := by
  simp only [ent,mul_sub,sum_sub_distrib,mul_neg,sum_neg_distrib,sub_neg_eq_add]
  have e : (∑ i, u i*(∑ x, v i x*log (p x))) = ∑ x, p x*log (p x) := by
    simp only [mul_sum,← mul_assoc]
    rw [sum_comm]; simp only [← sum_mul,mix]
  rw [e]; ring

theorem price_from_messages (u : I → ℝ) (v : I → X → ℝ) (p : X → ℝ) (cost : I → ℝ)
    (hu : ∀ i, 0 ≤ u i) (mix : ∀ x, ∑ i, u i*v i x = p x)
    (necessary : ∀ i, cost i ≤ ∑ x, v i x*(log (v i x)-log (p x))) :
    ∑ i, u i*cost i ≤ ent p - ∑ i, u i*ent (v i) := by
  rw [conditional_information _ _ _ mix]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (necessary i) (hu i)

theorem posterior_telescoping (H I : ℕ → ℝ) (n : ℕ)
    (step : ∀ k < n, I k ≤ H k - H (k+1)) :
    ∑ k ∈ range n, I k ≤ H 0 - H n := by
  have h := sum_le_sum (s:=range n) (fun k hk => step k (mem_range.mp hk))
  simpa only [sum_range_sub'] using h

end
end Release
