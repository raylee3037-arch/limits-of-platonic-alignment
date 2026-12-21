import Perturb

/-! The reverse implication in the pruning test. The closure, rather
than a claim that every frame in the final space is predictive, is
what permits universal closed accuracy bounds. -/
namespace Platonic
noncomputable section
open Align Approx Function Finset Module Filter
open scoped InnerProductSpace Classical Topology
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {J : Type} {m : ℕ}

theorem tilt_separates (t : Tests J E) (V : Submodule ℝ E)
    {u : Fin m → E} (o : Orthonormal ℝ u) (k : Fin m) (w : E)
    (p : ∀ j, ⟪w,u j⟫_ℝ = 0) (j : J)
    (a : ¬ dead t V j → (∀ i, t.read j (u i) = 0) → t.read j w ≠ 0) :
    ∀ᶠ r in 𝓝[≠] (0:ℝ), (∀ i, t.read j (tilt u k w r i) = 0) → dead t V j := by
  by_cases b : dead t V j
  · exact Eventually.of_forall fun _ _ => b
  by_cases c : ∀ i, t.read j (u i) = 0
  · have nz : ∀ᶠ r in 𝓝[≠] (0:ℝ), r ≠ 0 := self_mem_nhdsWithin
    filter_upwards [nz] with r hr h
    have z := h k
    simp only [tilt,↓reduceIte,NormedSpace.normalize,map_smul,map_add,c,zero_add,
      smul_eq_mul] at z
    exact False.elim ((mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr
      (tilt_nonzero o p k r))) (mul_ne_zero hr (a b c))) z)
  obtain ⟨i,e⟩ := not_forall.mp c
  have l := tendsto_pi_nhds.mp (tilt_limit o w k) i
  have d := (t.read j).continuous_of_finiteDimensional.continuousAt.tendsto.comp l
  filter_upwards [d.eventually_ne e] with r hr h
  exact False.elim (hr (h i))

def anchored (V : Submodule ℝ E) (fix : Set (Fin m)) (b : Fin m → E) :=
  {u : Fin m → E | Orthonormal ℝ u ∧ Includes V u ∧ ∀ j ∈ fix, u j = b j}

variable [Fintype J]

theorem perturb_on_stable (t : Tests J E) {V : Submodule ℝ E} (stable : prune t V = V)
    {fix : Set (Fin m)} {b u : Fin m → E} (hu : u ∈ anchored V fix b)
    {k : Fin m} (free : k ∉ fix) :
    ∃ F : ℝ → Fin m → E, Tendsto F (𝓝[≠] (0:ℝ)) (𝓝 u) ∧
      ∀ᶠ r in 𝓝[≠] (0:ℝ), F r ∈ anchored V fix b ∧ Consistent t (F r) := by
  obtain ⟨o,a,z⟩ := hu
  obtain ⟨v,hv,l⟩ := detect t V univ
  let w := residual u v
  have hw : w ∈ V := residual_mem a hv
  have p : ∀ j, ⟪w,u j⟫_ℝ = 0 := residual_orth o v
  have h : ∀ᶠ r in 𝓝[≠] (0:ℝ), ∀ j,
      (∀ i, t.read j (tilt u k w r i) = 0) → dead t V j := by
    refine eventually_all.mpr fun j => tilt_separates t V o k w p j ?_
    intro y e
    rw [show w = residual u v from rfl,residual_read t u j e]
    exact l j (mem_univ _) y
  refine ⟨tilt u k w,tilt_limit o w k,?_⟩
  filter_upwards [h] with r hr
  have c := tilt_mem a hw k r
  refine ⟨⟨tilt_orth o p k r,c,?_⟩,distinguishes_suffices stable c hr⟩
  intro j hj
  have e : j ≠ k := fun he => free (he ▸ hj)
  simp [tilt,e,z j hj]

def finalSpace (t : Tests J E) (V : Submodule ℝ E) := descend t V (finrank ℝ V)

theorem pruned_dense (t : Tests J E) {V : Submodule ℝ E} {fix : Set (Fin m)}
    {b u : Fin m → E} {k : Fin m} (free : k ∉ fix)
    (hu : u ∈ anchored (finalSpace t V) fix b) :
    u ∈ closure {f | f ∈ anchored V fix b ∧ Consistent t f} := by
  obtain ⟨F,hF,h⟩ := perturb_on_stable t (stable_at_rank t V) hu free
  refine mem_closure_of_tendsto hF ?_
  filter_upwards [h] with r a
  exact ⟨⟨a.1.1,fun j => descend_le _ _ _ (a.1.2.1 j),a.1.2.2⟩,a.2⟩

theorem pruning_iff (t : Tests J E) (V : Submodule ℝ E) (fix : Set (Fin m)) (b : Fin m → E)
    {k : Fin m} (free : k ∉ fix) :
    (∃ f ∈ anchored V fix b, Consistent t f) ↔ (anchored (finalSpace t V) fix b).Nonempty := by
  constructor
  · rintro ⟨f,⟨a,c,d⟩,e⟩
    exact ⟨f,a,never_cut e c _,d⟩
  rintro ⟨u,h⟩
  obtain ⟨F,_,a⟩ := perturb_on_stable t (stable_at_rank t V) h free
  obtain ⟨r,c,d⟩ := a.exists
  exact ⟨F r,⟨c.1,fun j => descend_le _ _ _ (c.2.1 j),c.2.2⟩,d⟩

theorem closed_test_iff (t : Tests J E) (V : Submodule ℝ E) (fix : Set (Fin m))
    (b : Fin m → E) {k : Fin m} (free : k ∉ fix) {C : Set (Fin m → E)} (hC : IsClosed C) :
    (∀ f ∈ anchored V fix b, Consistent t f → f ∈ C) ↔
    ∀ f ∈ anchored (finalSpace t V) fix b, f ∈ C := by
  constructor
  · intro h f hf
    exact closure_minimal (fun g a => h g a.1 a.2) hC (pruned_dense t free hf)
  rintro h f ⟨a,c,d⟩ e
  exact h f ⟨a,never_cut e c _,d⟩

end
end Platonic
