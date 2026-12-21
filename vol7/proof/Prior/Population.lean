import Joint
import Exchange

/-! End-to-end tests with different history spaces, native positive-pair
laws, and arbitrary evaluation maps. All error budgets in this file are
TOTALS (paper budgets multiplied by m). -/
namespace Platonic
noncomputable section
open Approx Align Finset
open scoped InnerProductSpace Classical
variable {S I G : Type} {X : I → Type} [∀ i, Fintype (X i)] {m : ℕ}

def trained (d : ∀ i, Native (X i) m) (v : ∀ i, S → X i) (i : I) :=
  {u : S → Vec m | ∃ f, Optimal (d i) f ∧ u = f ∘ v i}

def baseK (d : ∀ i, Native (X i) m) (v : ∀ i, S → X i) (i : I) :=
  gram ((d i).base ∘ v i)

theorem trained_nonempty (d : ∀ i, Native (X i) m) (v : ∀ i, S → X i) (i : I) :
    (trained d v i).Nonempty := ⟨_,_,native_attains (d i),rfl⟩

theorem data_iff (d : ∀ i, Native (X i) m) (c : ∀ i, Clean (d i)) (v : ∀ i, S → X i) :
    OneGram (trained d v) ↔
    (∀ i, Invisible (d i) (v i)) ∧ ∃ K, ∀ i, baseK d v i = K := by
  constructor
  · rintro ⟨K,h⟩
    have e : ∀ i, baseK d v i = K := fun i => h i _ ⟨_,native_attains (d i),rfl⟩
    refine ⟨fun i => (frozen_iff _ (c i) _).mp ?_,K,e⟩
    exact fun f hf => (h i _ ⟨f,hf,rfl⟩).trans (e i).symm
  rintro ⟨a,K,b⟩
  refine ⟨K,?_⟩
  rintro i _ ⟨f,hf,rfl⟩
  exact (invisible_freezes (d i) (v i) (a i) hf (native_attains _)).trans (b i)

/-- The exact all-optima test. The right hand side checks only the
spectral data of the individual laws, pulled to paired histories. -/
theorem population_exact [Nontrivial I] (d : ∀ i, Native (X i) m)
    (c : ∀ i, Clean (d i)) (v : ∀ i, S → X i) :
    AllTuples (trained d v) ↔
    (∀ i, Invisible (d i) (v i)) ∧ ∃ K, ∀ i, baseK d v i = K :=
  (independent_iff (trained_nonempty d v)).trans (data_iff d c v)

theorem population_common [Nonempty I] (d : ∀ i, Native (X i) m)
    (c : ∀ i, Clean (d i)) (v : ∀ i, S → X i) :
    OneTarget (trained d v) ↔
    (∀ i, Invisible (d i) (v i)) ∧ ∃ K, ∀ i, baseK d v i = K :=
  (common_iff (trained_nonempty d v)).trans (data_iff d c v)

theorem full_coverage [Nontrivial I] (d : ∀ i, Native (X i) m)
    (c : ∀ i, Clean (d i)) (v : ∀ i, S → X i) (hv : ∀ i, Function.Surjective (v i)) :
    AllTuples (trained d v) ↔
    (∀ i j, ¬ SplitAt (d i).band j) ∧ ∃ K, ∀ i, baseK d v i = K := by
  rw [population_exact d c v]
  exact and_congr_left' (forall_congr' fun i => coverage_iff _ (hv i))

def spectralK (d : ∀ i, Native (X i) m) (v : ∀ i, S → X i) (i : I) :=
  {K : S → S → ℝ | ∃ f, White (d i).p f ∧ TopCondition (d i).band (cols (d i).p f)
    ∧ gram (f ∘ v i) = K}

theorem trained_kernel (d : ∀ i, Native (X i) m) (v : ∀ i, S → X i) (i : I) :
    ImageK (trained d v) i = spectralK d v i := by
  ext K
  constructor
  · rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩
    obtain ⟨a,b⟩ := (native_iff _ _).mp hf
    exact ⟨f,a,b,rfl⟩
  rintro ⟨f,a,b,rfl⟩
  exact ⟨_,⟨f,(native_iff _ _).mpr ⟨a,b⟩,rfl⟩,rfl⟩

variable [Fintype S]

/-- Simultaneous approximation. There is no rotation or encoder loss
in the input criterion, and no gap, stationarity or common training
law assumption. The same rank-m factor serves every evaluation group. -/
theorem population_approx (d : ∀ i, Native (X i) m) (v : ∀ i, S → X i)
    (w : G → S → ℝ) (b : I → I → G → ℝ) :
    (∀ u, (∀ i, u i ∈ trained d v i) → Fits w b u) ↔
    ∀ K, (∀ i, K i ∈ spectralK d v i) → BlockFits m w b K := by
  simp only [all_block_iff,trained_kernel]

theorem population_anchor (d : ∀ i, Native (X i) m) (v : ∀ i, S → X i)
    (w : G → S → ℝ) (b : I → G → ℝ) (A : (S → Vec m) → Prop) :
    (∃ h, A h ∧ ∀ i, ∀ f ∈ trained d v i, ∃ Q : Rotation m, ∀ g,
      ∑ s, w g s * ‖h s-Q (f s)‖^2 ≤ b i g) ↔
    ∃ h, A h ∧ ∀ i, ∀ K ∈ spectralK d v i, ∃ x : S → Vec m, gram x = K ∧
      ∀ g, ∑ s, w g s * ‖h s-x s‖^2 ≤ b i g := by
  refine exists_congr fun h => and_congr_right fun _ => ?_
  simp only [anchor_iff,trained_kernel]

def almost (d : ∀ i, Native (X i) m) (v : ∀ i, S → X i) (η : I → ℝ) (i : I) :=
  {u : S → Vec m | ∃ f, (White (d i).p f ∧ ∀ g : X i → Vec m, White (d i).p g →
    positiveCost (d i).π f ≤ positiveCost (d i).π g + η i) ∧ u = f ∘ v i}

def sublevelK (d : ∀ i, Native (X i) m) (v : ∀ i, S → X i) (η : I → ℝ) (i : I) :=
  {K : S → S → ℝ | ∃ f, White (d i).p f ∧
    2 * ∑ j, shortfall (d i).band (cols (d i).p f) j ≤ η i ∧ gram (f ∘ v i) = K}

omit [Fintype S] in
theorem sublevel_kernel (d : ∀ i, Native (X i) m) (v : ∀ i, S → X i)
    (η : I → ℝ) (i : I) : ImageK (almost d v η) i = sublevelK d v η i := by
  ext K
  constructor
  · rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩
    obtain ⟨a,b⟩ := (near_iff _ _ _).mp hf
    exact ⟨f,a,b,rfl⟩
  rintro ⟨f,a,b,rfl⟩
  exact ⟨_,⟨f,(near_iff _ _ _).mpr ⟨a,b⟩,rfl⟩,rfl⟩

theorem population_near (d : ∀ i, Native (X i) m) (v : ∀ i, S → X i)
    (η : I → ℝ) (w : G → S → ℝ) (b : I → I → G → ℝ) :
    (∀ u, (∀ i, u i ∈ almost d v η i) → Fits w b u) ↔
    ∀ K, (∀ i, K i ∈ sublevelK d v η i) → BlockFits m w b K := by
  simp only [all_block_iff,sublevel_kernel]

/-- Direct pooled test by singular values. Neither of the deployed
frames is assumed white under p. No choice of a target frame. -/
theorem population_pooled {A B : Type} [Fintype A] [Fintype B]
    (a : Native A m) (d : Native B m) (x : S → A) (y : S → B)
    {p : S → ℝ} (hp : ∀ s, 0 < p s) (b : ℝ) :
    (∀ f, Optimal a f → ∀ g, Optimal d g →
      ∃ Q : Rotation m, err p (f ∘ x) (Q ∘ (g ∘ y)) ≤ b) ↔
    ∀ f, White a.p f ∧ TopCondition a.band (cols a.p f) →
    ∀ g, White d.p g ∧ TopCondition d.band (cols d.p g) →
      fixedFloor p (f ∘ x) (g ∘ y) ≤ b := by
  simp only [native_iff,fixed_iff hp]

end
end Platonic
