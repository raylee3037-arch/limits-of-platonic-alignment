import SpectralWindow

/-! The same one-matrix test brackets the simultaneous all-pairs optimum. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
variable {S X Y : Type} [Fintype S] {p : S → ℝ} {m : ℕ}
variable {I : Type} [Fintype I] {V : I → Type}

theorem local_square (hp : ∀ s, 0 < p s) (x : S → X) {f : X → Vec m}
    (hf : White p (f ∘ x)) (a : Vec m) (ha : ‖a‖ = 1) (b : Space S) :
    ⟪synth (cols p (f ∘ x)) a,b⟫_ℝ ^ 2 ≤ ‖(view p x).orthogonalProjectionOnto b‖^2 := by
  obtain ⟨ho,hm⟩ := (local_cols hp (x := x)).mp ⟨hf,fun _ _ e => congrArg f e⟩
  have h : synth (cols p (f ∘ x)) a ∈ view p x := by
    rw [synth_apply]
    exact Submodule.sum_mem _ fun j _ => (view p x).smul_mem _ (hm j)
  let u : view p x := ⟨_,h⟩
  have he : ‖u‖ = 1 := (synth_norm ho a).trans ha
  have ht := abs_real_inner_le_norm u ((view p x).orthogonalProjectionOnto b)
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,he,one_mul] at ht
  have e := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at e
  exact e

theorem bundle_inner (p : S → ℝ) (u : I → S → Vec m)
    {z : Fin m → view p id} (hz : ∀ j, (z j).val = bundle p u j)
    (a : Vec m) (b : view p id) :
    ⟪synth z a,b⟫_ℝ = ∑ i, ⟪synth (cols p (u i)) a,b.val⟫_ℝ := by
  simp only [synth_apply,sum_inner,real_inner_smul_left]
  simp only [Submodule.coe_inner,hz,bundle,sum_inner,mul_sum]
  rw [sum_comm]

theorem pooled_bound (hp : ∀ s, 0 < p s) {v : ∀ i, S → V i}
    {f : ∀ i, V i → Vec m} (hf : ∀ i, White p (f i ∘ v i))
    {z : Fin m → view p id} (hz : ∀ j, (z j).val = bundle p (fun i => f i ∘ v i) j)
    (a : Vec m) (ha : ‖a‖ = 1) (b : view p id) :
    ⟪synth z a,b⟫_ℝ ^ 2 ≤ (Fintype.card I : ℝ) * ‖stack p v b‖^2 := by
  rw [bundle_inner _ _ hz,stack_norm]
  let t (i : I) := ⟪synth (cols p (f i ∘ v i)) a,b.val⟫_ℝ
  have h : (∑ i, t i)^2 ≤ (Fintype.card I : ℝ) * ∑ i, (t i)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) t
  exact h.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => local_square hp (v i) (hf i) a ha b.val) (by positivity))

theorem bundle_bound [Nonempty I] (hp : ∀ s, 0 < p s) {v : ∀ i, S → V i}
    {f : ∀ i, V i → Vec m} (hf : ∀ i, White p (f i ∘ v i)) :
    let w := bundle p (fun i => f i ∘ v i)
    score w w ≤ (Fintype.card I : ℝ) * capacity p v m := by
  let u (i : I) := f i ∘ v i
  let w := bundle p u
  have hw (j : Fin m) : w j ∈ view p id := by
    apply Submodule.sum_mem
    intro i _
    exact ((local_cols hp (x := id)).mp ⟨hf i,fun _ _ e => congrArg (u i) e⟩).2 j
  let z : Fin m → view p id := fun j => ⟨_,hw j⟩
  have hd : Fits p v m := fun i => (local_dimension hp (v i)).mp ⟨f i,hf i⟩
  obtain ⟨a,b,ha,hb,he,_⟩ := ky_attain (synth z) (m := m) (by simp) (world_room hp hd)
  have ht (i : Fin m) : (synth z).singularValues i ^ 2 ≤
      (Fintype.card I : ℝ) * ‖stack p v (b i)‖^2 := by
    have h := pooled_bound hp hf (z := z) (fun _ => rfl) (a i) (ha.norm_eq_one i) (b i)
    rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,hb.norm_eq_one,one_pow,mul_one] at h
    exact h
  have hscore : score w w = powerSum (synth z) m := by
    rw [← full_power _ (axes m) (by simp)]
    simp only [score,real_inner_self_eq_norm_sq,on_axis]
    rfl
  change score w w ≤ _
  rw [hscore,powerSum]
  exact (sum_le_sum (fun i _ => ht i)).trans (by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (power_upper (stack p v) hb) (by positivity))

theorem pooled_necessary [Nonempty I] (hp : ∀ s, 0 < p s) {v : ∀ i, S → V i} {b : ℝ}
    (h : Together p v m b) : (Fintype.card I : ℝ) * lossBound p v m ≤ b := by
  obtain ⟨f,Q,hf,e⟩ := h
  have hq (i : I) : White p ((Q i ∘ f i) ∘ v i) := white_rotate (hf i) (Q i)
  change pairSum p (fun i => (Q i ∘ f i) ∘ v i) ≤ b at e
  rw [pair_sum_eq hp hq] at e
  unfold lossBound
  have h' := bundle_bound hp hq
  dsimp only at h'
  linarith only [e,h']

theorem bundle_compare (hp : ∀ s, 0 < p s) {u : I → S → Vec m} (hu : ∀ i, White p (u i))
    {h : S → Vec m} (hh : White p h) (c : ℝ) :
    pairSum p u ≤ (Fintype.card I : ℝ)^2*m -
      c * (2 * Fintype.card I * m - ∑ i, err p h (u i)) + c^2*m := by
  let z := cols p h
  have hz : score z z = m := by
    have ho := ((white_cols hp).mp hh).1
    simp [score,z,ho.norm_eq_one]
  have e : ∑ i, err p h (u i) =
      (Fintype.card I : ℝ)*(2*m) - 2 * score z (bundle p u) := by
    rw [bundle_score]
    simp only [err_eq hp hh (hu _),sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
      score,z]
    ring
  have t := complete_square (fun j => c • z j) (bundle p u)
  have q : score (fun j => c • z j) (bundle p u) = c * score z (bundle p u) := by
    simp only [score,real_inner_smul_left,mul_sum]
  have r : score (fun j => c • z j) (fun j => c • z j) = c^2 * score z z := by
    simp only [score,real_inner_smul_left,real_inner_smul_right,mul_sum,sq,mul_assoc]
  rw [q,r,hz] at t
  rw [pair_sum_eq hp hu,e]
  linarith only [t]

theorem pooled_sufficient [Nonempty I] (hp : ∀ s, 0 < p s) {v : ∀ i, S → V i}
    (hd : Fits p v m) (c : ℝ) (hc : 0 ≤ c) :
    Together p v m ((Fintype.card I : ℝ)^2*m - 2*c*capacity p v m + c^2*m) := by
  obtain ⟨h,f,Q,hh,hf,e⟩ := spectral_sufficient hp hd
  refine ⟨f,Q,hf,(bundle_compare hp (fun i => white_rotate (hf i) (Q i)) hh c).trans ?_⟩
  unfold lossBound at e
  linarith only [mul_le_mul_of_nonneg_left e hc]

end
end Approx
