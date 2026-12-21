import Population

/-! Directed positive laws in the identity-loss case and physical
interpretation of the exact common representation. -/
namespace Platonic
noncomputable section
open Align Approx Function Finset
open scoped InnerProductSpace Classical
variable {S Z X I : Type} {m : ℕ}

def symPairs (π : X → X → ℝ) (x y : X) := (π x y + π y x)/2
def endpoint [Fintype X] (π : X → X → ℝ) (x : X) :=
  ((∑ y, π x y) + ∑ y, π y x)/2

theorem sym_valid [Fintype X] {π : X → X → ℝ} (h : ∀ x y, 0 ≤ π x y) :
    PositivePairs (endpoint π) (symPairs π) := by
  constructor
  · exact fun x y => div_nonneg (add_nonneg (h x y) (h y x)) (by norm_num)
  · exact fun x y => by rw [symPairs,symPairs,add_comm]
  intro x
  simp only [endpoint,symPairs,← sum_div,sum_add_distrib]

theorem sym_cost [Fintype X] (π : X → X → ℝ) (f : X → Vec m) :
    positiveCost (symPairs π) f = positiveCost π f := by
  have e : ∑ x, ∑ y, π y x * ‖f x-f y‖^2 = positiveCost π f := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [norm_sub_rev]
  unfold positiveCost at *
  simp only [symPairs,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib,e]
  ring

def distanceK (K : S → S → ℝ) (s t : S) := K s s + K t t - 2*K s t
theorem distance_iff (f : S → Vec m) (s t : S) :
    distanceK (gram f) s t = 0 ↔ f s = f t := by
  have h : distanceK (gram f) s t = ‖f s - f t‖^2 := by
    rw [distanceK,norm_sub_sq_real]
    simp only [gram,real_inner_self_eq_norm_sq]
    ring
  rw [h,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero]

/-- The named state may be coarser than the complete path. This
equivalence requires injectivity only on the named state, not on history. -/
theorem faithful_state_iff {V : I → Set (S → Vec m)} [Nonempty I]
    (feas : ∀ i, (V i).Nonempty) (z : S → Z) (hz : Surjective z) :
    (∃ h : Z → Vec m, Injective h ∧ ∀ i, ∀ f ∈ V i, Rotates f (h ∘ z)) ↔
    ∃ K, (∀ i, ∀ f ∈ V i, gram f = K) ∧
      (∀ s t, distanceK K s t = 0 ↔ z s = z t) := by
  constructor
  · rintro ⟨h,hi,u⟩
    refine ⟨gram (h ∘ z),fun i f hf => rotated_gram (u i f hf),fun s t => ?_⟩
    rw [distance_iff,comp_apply,comp_apply,hi.eq_iff]
  rintro ⟨K,a,b⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨f,hf⟩ := feas i
  have c (s t : S) : f s = f t ↔ z s = z t := by
    rw [← distance_iff,a _ _ hf,b]
  have through : FactorsThrough f z := fun s t => (c s t).mpr
  let h := extend z f (fun _ => 0)
  have he (s : S) : h (z s) = f s := through.extend_apply (fun _ => 0) s
  refine ⟨h,?_,?_⟩
  · intro x y e
    obtain ⟨s,rfl⟩ := hz x
    obtain ⟨t,rfl⟩ := hz y
    rw [he,he] at e
    exact (c s t).mp e
  have eq : h ∘ z = f := funext he
  rw [eq]
  exact fun j g hg => gram_rotation ((a j g hg).trans (a i f hf).symm)

theorem forced_common_source {V : I → Type} [∀ i, Fintype (V i)]
    (d : ∀ i, Native (V i) m) (v : ∀ i, S → V i) (h : S → Vec m)
    (a : ∀ i, ∀ f ∈ trained d v i, Rotates f h) : FactorsThrough h (label v) := by
  apply (common_label v h).mp
  intro i s t e
  obtain ⟨Q,b⟩ := a i _ ⟨_,native_attains (d i),rfl⟩
  apply Q.injective
  rw [← b,← b,comp_apply,comp_apply,e]

theorem state_must_be_recoverable {V : I → Type} [∀ i, Fintype (V i)]
    (d : ∀ i, Native (V i) m) (v : ∀ i, S → V i) (z : S → Z) {h : Z → Vec m}
    (hi : Injective h) (a : ∀ i, ∀ f ∈ trained d v i, Rotates f (h ∘ z)) :
    ∀ i, FactorsThrough z (v i) := by
  have e := (common_label v (h ∘ z)).mpr (forced_common_source d v (h ∘ z) a)
  exact fun i _ _ b => hi (e i b)

end
end Platonic
