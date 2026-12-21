import Orbits
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! There may be arbitrarily many instants, environments or modalities.
Any infeasibility for a fixed tuple and closed tests already occurs
on finitely many of those tests. -/
namespace Platonic
noncomputable section
open Align Set
open scoped InnerProductSpace Classical
variable {I S G : Type} {m : ℕ}

def orbit (f : S → Vec m) := {x : S → Vec m | gram x = gram f}

theorem orbit_closed (f : S → Vec m) : IsClosed (orbit f) := by
  have h : orbit f = ⋂ s, ⋂ t, {x : S → Vec m | ⟪x s,x t⟫_ℝ = gram f s t} := by
    ext x
    simp only [orbit,mem_ofPred_eq,mem_iInter,funext_iff,gram]
  rw [h]
  exact isClosed_iInter fun s => isClosed_iInter fun t =>
    isClosed_eq ((continuous_apply s).inner (continuous_apply t)) continuous_const

theorem orbit_compact (f : S → Vec m) : IsCompact (orbit f) := by
  refine (isCompact_univ_pi (fun s : S => isCompact_sphere (0 : Vec m) ‖f s‖)).of_isClosed_subset
    (orbit_closed f) ?_
  intro x hx s _
  obtain ⟨Q,e⟩ := gram_rotation (show gram x = gram f from hx)
  simp only [Metric.mem_sphere,dist_zero_right,e,Q.norm_map]

def orbitBundle (f : I → S → Vec m) := Set.pi univ fun i => orbit (f i)

theorem bundle_iff (x f : I → S → Vec m) :
    x ∈ orbitBundle f ↔ ∃ Q : I → Rotation m, x = fun i s => Q i (f i s) := by
  constructor
  · intro h
    have a : ∀ i, ∃ R : Rotation m, ∀ s, x i s = R (f i s) :=
      fun i => gram_rotation (h i (mem_univ _))
    choose Q hQ using a
    exact ⟨Q,funext fun i => funext (hQ i)⟩
  rintro ⟨Q,rfl⟩ i _
  exact rotated_gram (f := fun s => Q i (f i s)) (g := f i) ⟨Q i,fun s => rfl⟩

theorem horizon_iff (f : I → S → Vec m) (C : G → Set (I → S → Vec m))
    (c : ∀ g, IsClosed (C g)) :
    (∃ Q : I → Rotation m, ∀ g, (fun i s => Q i (f i s)) ∈ C g) ↔
    ∀ u : Finset G, ∃ Q : I → Rotation m, ∀ g ∈ u, (fun i s => Q i (f i s)) ∈ C g := by
  constructor
  · rintro ⟨Q,q⟩ u
    exact ⟨Q,fun i _ => q i⟩
  intro h
  have a : IsCompact (orbitBundle f) := isCompact_univ_pi fun i => orbit_compact (f i)
  have b : ∀ u : Finset G, (orbitBundle f ∩ ⋂ i ∈ u, C i).Nonempty := by
    intro u
    obtain ⟨Q,q⟩ := h u
    refine ⟨_,(bundle_iff _ f).mpr ⟨Q,rfl⟩,?_⟩
    exact mem_iInter.mpr fun i => mem_iInter.mpr fun hi => q i hi
  obtain ⟨x,hx,hc⟩ := a.inter_iInter_nonempty C c b
  obtain ⟨Q,rfl⟩ := (bundle_iff x f).mp hx
  exact ⟨Q,mem_iInter.mp hc⟩

/-- No global rotation iff there is a finite obstruction. Each
singleton can be feasible even if a two-element set already fails. -/
theorem pointwise_iff (f : I → S → Vec m) (b : I → I → S → ℝ) :
    (∃ Q : I → Rotation m, ∀ s i j, ‖Q i (f i s)-Q j (f j s)‖^2 ≤ b i j s) ↔
    ∀ u : Finset S, ∃ Q : I → Rotation m, ∀ s ∈ u, ∀ i j,
      ‖Q i (f i s)-Q j (f j s)‖^2 ≤ b i j s := by
  let C (s : S) := {x : I → S → Vec m | ∀ i j, ‖x i s - x j s‖^2 ≤ b i j s}
  have h (s : S) : IsClosed (C s) := by
    unfold C
    simp only [ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le ?_ continuous_const
    fun_prop
  exact horizon_iff f C h

end
end Platonic
