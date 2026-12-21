import Prune
import Visible
import Mathlib.Analysis.Normed.Module.Normalize

/-! Simultaneously separate all distinguishable context pairs with
one arbitrarily small change to a free column of an orthonormal frame. -/
namespace Platonic
noncomputable section
open Align Approx Function Finset Module Filter NormedSpace
open scoped InnerProductSpace Classical Topology
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Type} {m : ℕ}

/-- A single vector detects all the nonzero functionals on V. -/
theorem detect (t : Tests J E) (V : Submodule ℝ E) (s : Finset J) :
    ∃ v ∈ V, ∀ j ∈ s, ¬ dead t V j → t.read j v ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,V.zero_mem,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨u,hu,h⟩ := ih
    by_cases z : dead t V i
    · refine ⟨u,hu,?_⟩
      intro j a b
      rcases mem_insert.mp a with e|e
      · exact False.elim (b (e ▸ z))
      exact h _ e b
    obtain ⟨w,hw,nz⟩ := not_forall.mp z |>.imp fun w p => not_imp.mp p
    let bad (j : J) := -(t.read j u) / (t.read j w)
    obtain ⟨r,hr⟩ := ((insert i s).image bad).exists_notMem
    refine ⟨u+r • w,V.add_mem hu (V.smul_mem _ hw),?_⟩
    intro j hj live eq
    rw [map_add,map_smul,smul_eq_mul] at eq
    by_cases a : t.read j w = 0
    · rw [a,mul_zero,add_zero] at eq
      rcases mem_insert.mp hj with e|e
      · subst j;contradiction
      exact h j e live eq
    have e : r = bad j := (eq_div_iff a).mpr (by linarith)
    exact hr (mem_image.mpr ⟨j,hj,e.symm⟩)

def residual (u : Fin m → E) (v : E) := v - proj u v

theorem residual_orth {u : Fin m → E} (o : Orthonormal ℝ u) (v : E) (j : Fin m) :
    ⟪residual u v,u j⟫_ℝ = 0 := by
  rw [residual,inner_sub_left,proj,o.inner_left_fintype]
  simp

theorem residual_read (t : Tests J E) (u : Fin m → E) (j : J)
    (eq : ∀ i, t.read j (u i) = 0) (v : E) :
    t.read j (residual u v) = t.read j v := by
  simp [residual,proj,map_sum,eq]

theorem residual_mem {u : Fin m → E} {V : Submodule ℝ E} (h : Includes V u)
    {v : E} (a : v ∈ V) : residual u v ∈ V :=
  V.sub_mem a (V.sum_mem fun j _ => V.smul_mem _ (h j))

def tilt (u : Fin m → E) (k : Fin m) (w : E) (r : ℝ) (j : Fin m) :=
  if j=k then NormedSpace.normalize (u k+r • w) else u j

theorem tilt_nonzero {u : Fin m → E} (o : Orthonormal ℝ u)
    {w : E} (p : ∀ j, ⟪w,u j⟫_ℝ = 0) (k : Fin m) (r : ℝ) : u k + r • w ≠ 0 := by
  intro h
  have a := congrArg (fun v => ⟪v,u k⟫_ℝ) h
  simp [inner_add_left,real_inner_smul_left,p,o.norm_eq_one] at a

theorem tilt_orth {u : Fin m → E} (o : Orthonormal ℝ u)
    {w : E} (p : ∀ j, ⟪w,u j⟫_ℝ = 0) (k : Fin m) (r : ℝ) :
    Orthonormal ℝ (tilt u k w r) := by
  have a (j : Fin m) (e : k ≠ j) :
      ⟪NormedSpace.normalize (u k+r • w),u j⟫_ℝ = 0 := by
    simp only [NormedSpace.normalize,real_inner_smul_left,inner_add_left,p,o.inner_eq_zero e,
      mul_zero,add_zero]
  rw [orthonormal_iff_ite]
  intro i j
  by_cases x : i = k <;> by_cases y : j = k
  · subst i;subst j
    simp only [tilt,↓reduceIte,real_inner_self_eq_norm_sq,
      norm_normalize (tilt_nonzero o p k r),one_pow]
  · subst i
    simp [tilt,y,Ne.symm y,a j (Ne.symm y)]
  · subst j
    rw [real_inner_comm]
    simp [tilt,x,a i (Ne.symm x)]
  simp only [tilt,x,y,↓reduceIte,orthonormal_iff_ite.mp o]

theorem tilt_mem {u : Fin m → E} {V : Submodule ℝ E}
    (h : Includes V u) {w : E} (a : w ∈ V) (k : Fin m) (r : ℝ) :
    Includes V (tilt u k w r) := by
  intro j
  unfold tilt
  split
  · exact V.smul_mem _ (V.add_mem (h k) (V.smul_mem _ a))
  exact h j

theorem tilt_limit {u : Fin m → E} (o : Orthonormal ℝ u) (w : E) (k : Fin m) :
    Tendsto (tilt u k w) (𝓝[≠] (0:ℝ)) (𝓝 u) := by
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases e : j=k
  · subst j
    have a : Tendsto (fun r : ℝ => u k + r • w) (𝓝[≠] (0:ℝ)) (𝓝 (u k)) := by
      have h : Tendsto (fun x : ℝ => x) (𝓝[≠] (0:ℝ)) (𝓝 (0:ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := u k)).add
        (h.smul (tendsto_const_nhds (x := w)))
    simpa [tilt,NormedSpace.normalize,o.norm_eq_one] using
      (a.norm.inv₀ (by rw [o.norm_eq_one];norm_num)).smul a
  simp [tilt,e]

end
end Platonic
