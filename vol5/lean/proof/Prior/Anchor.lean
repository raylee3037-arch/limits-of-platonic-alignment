import View

/-! Eliminate a local frame against any array of world columns. Its optimum
is a nuclear norm. This also handles rank-deficient projected targets. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
variable {S X Y : Type} [Fintype S] {p : S → ℝ} {m : ℕ}
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

abbrev axes (m : ℕ) := EuclideanSpace.basisFun (Fin m) ℝ

theorem rows_orthogonal {u : Fin m → Vec m} (hu : Orthonormal ℝ u) (j k : Fin m) :
    ∑ i, ⟪axes m j,u i⟫_ℝ * ⟪axes m k,u i⟫_ℝ = if j = k then 1 else 0 := by
  have hg (i l : Fin m) : ⟪u i,u l⟫_ℝ = ⟪axes m i,axes m l⟫_ℝ := by
    rw [orthonormal_iff_ite.mp hu,orthonormal_iff_ite.mp (axes m).orthonormal]
  obtain ⟨Q,e⟩ := (rotation_iff_gram _ _).mpr hg
  rw [← orthonormal_iff_ite.mp (axes m).orthonormal j k,
    ← ((axes m).map Q).sum_inner_mul_inner]
  apply sum_congr rfl
  intro i _
  rw [e,real_inner_comm (axes m k)]
  rfl

theorem support_attain (T : Vec m →ₗ[ℝ] F) (hd : m ≤ finrank ℝ F) :
    ∃ v : Fin m → F, Orthonormal ℝ v ∧ ∑ j, ⟪T (axes m j),v j⟫_ℝ = ky T m := by
  obtain ⟨u,v,hu,hv,_,e⟩ := ky_attain T (by simp [Vec]) hd
  let w (j : Fin m) := ∑ i, ⟪axes m j,u i⟫_ℝ • v i
  refine ⟨w,?_,?_⟩
  · rw [orthonormal_iff_ite]
    intro j k
    unfold w
    rw [hv.inner_sum]
    simpa using rows_orthogonal hu j k
  · rw [← e]
    simp only [w,inner_sum,real_inner_smul_right]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    conv_rhs => rw [← (axes m).sum_repr' (u i)]
    simp only [map_sum,map_smul,sum_inner,real_inner_smul_left]

def projected (p : S → ℝ) (x : S → X) (z : Fin m → Space S) : Vec m →ₗ[ℝ] view p x :=
  (axes m).toBasis.constr ℝ (fun j => (view p x).orthogonalProjectionOnto (z j))

theorem projected_inner (x : S → X) (z : Fin m → Space S) (j : Fin m) (v : view p x) :
    ⟪projected p x z (axes m j),v⟫_ℝ = ⟪z j,v.val⟫_ℝ := by
  unfold projected
  rw [← (axes m).coe_toBasis, Basis.constr_basis]
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right v _

/-- Trace of the square root of the compressed observation projection. -/
def support (p : S → ℝ) (x : S → X) (z : Fin m → Space S) : ℝ := ky (projected p x z) m

def score (z t : Fin m → Space S) : ℝ := ∑ j, ⟪z j,t j⟫_ℝ

theorem score_bound (hp : ∀ s, 0 < p s) (x : S → X) (z : Fin m → Space S)
    {f : X → Vec m} (hf : White p (f ∘ x)) :
    score z (cols p (f ∘ x)) ≤ support p x z := by
  obtain ⟨v,hv,e⟩ := decode hp x hf
  unfold score support
  simp only [e,← projected_inner x z]
  exact ky_upper _ (axes m).orthonormal hv

theorem score_attain (hp : ∀ s, 0 < p s) {x : S → X} (z : Fin m → Space S)
    (hd : m ≤ finrank ℝ (view p x)) :
    ∃ f : X → Vec m, White p (f ∘ x) ∧ score z (cols p (f ∘ x)) = support p x z := by
  obtain ⟨v,hv,h⟩ := support_attain (projected p x z) hd
  obtain ⟨f,hf,e⟩ := encode hp x hv
  refine ⟨f,hf,?_⟩
  unfold score support
  simp only [e,← projected_inner x z,h]

end
end Approx
