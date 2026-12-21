import Midpoint

/-! Sharp minimax projection error. The same midpoint also minimizes
the equal mixture of the two projection losses. No invertibility of
the difference vectors, including coincident directions, is assumed. -/
namespace Relations
noncomputable section
open Finset Align Approx
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

theorem bessel_weak {I : Type} [Fintype I] (a : I → E)
    (ho : ∀ i j, i ≠ j → ⟪a i,a j⟫_ℝ = 0) (hn : ∀ i, ⟪a i,a i⟫_ℝ ≤ 1) (x : E) :
    ∑ i, ⟪a i,x⟫_ℝ^2 ≤ ‖x‖^2 := by
  classical
  let y := ∑ i, ⟪a i,x⟫_ℝ • a i
  have h₁ : ⟪y,x⟫_ℝ = ∑ i, ⟪a i,x⟫_ℝ^2 := by
    simp only [y,sum_inner,real_inner_smul_left,pow_two]
  have h₂ : ‖y‖^2 ≤ ∑ i, ⟪a i,x⟫_ℝ^2 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold y
    rw [sum_inner]
    apply sum_le_sum
    intro i _
    rw [inner_sum,sum_eq_single i]
    · rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← pow_two]
      exact mul_le_of_le_one_right (sq_nonneg _) (hn i)
    · intro j _ h
      rw [real_inner_smul_left,real_inner_smul_right,ho i j (Ne.symm h)]
      ring
    · simp
  have h := sq_nonneg ‖y-x‖
  rw [norm_sub_sq_real,h₁] at h
  linarith

variable {u v f : Fin m → E} {s : Fin m → ℝ}

def shadow (u v : Fin m → E) (i : Fin m) := (√2)⁻¹ • (u i-v i)
def capture (f u : Fin m → E) := ∑ j, ∑ i, ⟪u i,f j⟫_ℝ^2
def planeError (f u : Fin m → E) := (m:ℝ)-capture f u
def planeRadius (s : Fin m → ℝ) := ∑ i, (1-s i)/2

theorem shadow_gram (p : Principal u v s) (i j : Fin m) :
    ⟪shadow u v i,shadow u v j⟫_ℝ = if i=j then 1-s i else 0 := by
  have z : √(2:ℝ)^2=2 := Real.sq_sqrt (by norm_num)
  by_cases h : i=j
  · subst j
    rw [ite_eq_left rfl,shadow,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,norm_sub_sq_real,p.cross,ite_eq_left rfl,
      p.left.norm_eq_one,p.right.norm_eq_one]
    field_simp
    rw [z]
    ring
  · simp [shadow,real_inner_smul_left,real_inner_smul_right,inner_sub_left,
      inner_sub_right,orthonormal_iff_ite.mp p.left,orthonormal_iff_ite.mp p.right,
      real_inner_comm (u j) (v i),p.cross,h,Ne.symm h]

theorem mid_shadow (p : Principal u v s) (i j : Fin m) :
    ⟪bisect u v s i,shadow u v j⟫_ℝ=0 := by
  rw [shadow,real_inner_smul_right,inner_sub_right,(mid_inner p i j).1,(mid_inner p i j).2,
    sub_self,mul_zero]

theorem twin_bessel (p : Principal u v s) (x : E) :
    (∑ i, ⟪bisect u v s i,x⟫_ℝ^2) + ∑ i, ⟪shadow u v i,x⟫_ℝ^2 ≤ ‖x‖^2 := by
  let a := Sum.elim (bisect u v s) (shadow u v)
  have ho (i j : Fin m ⊕ Fin m) (h : i≠j) : ⟪a i,a j⟫_ℝ=0 := by
    cases i with
    | inl i =>
      cases j with
      | inl j => exact (mid_white p).2 (fun e => h (congrArg Sum.inl e))
      | inr j => exact mid_shadow p i j
    | inr i =>
      cases j with
      | inl j => exact (real_inner_comm _ _).trans (mid_shadow p j i)
      | inr j => exact (shadow_gram p i j).trans (ite_eq_right (fun e => h (congrArg Sum.inr e)))
  have hn (i : Fin m ⊕ Fin m) : ⟪a i,a i⟫_ℝ ≤ 1 := by
    cases i with
    | inl j => simp [a,(mid_white p).norm_eq_one]
    | inr j =>
      change ⟪shadow _ _ j,shadow _ _ j⟫_ℝ≤1
      rw [shadow_gram p,ite_eq_left rfl]
      exact sub_le_self _ (p.nonneg j)
  simpa only [a,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using bessel_weak a ho hn x

theorem trace_split (p : Principal u v s) (x : E) (i : Fin m) :
    ⟪u i,x⟫_ℝ^2+⟪v i,x⟫_ℝ^2 =
    (⟪bisect u v s i,x⟫_ℝ^2+⟪shadow u v i,x⟫_ℝ^2) + s i*⟪bisect u v s i,x⟫_ℝ^2 := by
  have h := half_pos (p.nonneg i)
  simp only [bisect,shadow,real_inner_smul_left,inner_add_left,inner_sub_left,
    mul_pow,inv_pow,half_sq (p.nonneg i),Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hs:=p.nonneg i
  field_simp
  ring

theorem capture_sum (p : Principal u v s) (hf : Orthonormal ℝ f) :
    capture f u + capture f v ≤ (m:ℝ) + ∑ i, s i := by
  let q (j i : Fin m) := s i*⟪bisect u v s i,f j⟫_ℝ^2
  have h (j : Fin m) :
      (∑ i, ⟪u i,f j⟫_ℝ^2)+(∑ i, ⟪v i,f j⟫_ℝ^2) ≤ 1 + ∑ i, q j i := by
    rw [← sum_add_distrib]
    simp only [trace_split p,sum_add_distrib]
    refine add_le_add ?_ le_rfl
    simpa only [hf.norm_eq_one,one_pow] using twin_bessel p (f j)
  have cap : ∑ j, ∑ i, q j i ≤ ∑ i, s i := by
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    unfold q
    rw [← mul_sum]
    exact mul_le_of_le_one_right (p.nonneg i) (local_cap (mid_white p) hf i)
  unfold capture
  rw [← sum_add_distrib]
  apply (sum_le_sum (s:=univ) fun i _ => h i).trans
  simpa [sum_add_distrib] using add_le_add (le_refl (m:ℝ)) cap

theorem center_plane (p : Principal u v s) :
    planeError (bisect u v s) u = planeRadius s ∧
    planeError (bisect u v s) v = planeRadius s := by
  have h (w : Fin m → E) (ho : ∀ i j, ⟪bisect u v s i,w j⟫_ℝ =
      if i=j then halfCos (s i) else 0) : planeError (bisect u v s) w = planeRadius s := by
    have eq (j : Fin m) : (∑ i, ⟪w i,bisect u v s j⟫_ℝ^2) = (1+s j)/2 := by
      rw [sum_eq_single j]
      · rw [real_inner_comm,ho,ite_eq_left rfl,half_sq (p.nonneg j)]
      · intro i _ ne
        rw [real_inner_comm,ho,ite_eq_right (Ne.symm ne),zero_pow (by decide : 2≠0)]
      · simp
    unfold planeError capture planeRadius
    simp only [eq]
    rw [show (m:ℝ) = ∑ _j : Fin m, (1:ℝ) by simp,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  exact ⟨h u (fun i j => (mid_inner p i j).1),h v (fun i j => (mid_inner p i j).2)⟩

theorem plane_radius_iff (p : Principal u v s) (r : ℝ) :
    (∃ f, Orthonormal ℝ f ∧ planeError f u ≤ r ∧ planeError f v ≤ r) ↔ planeRadius s ≤ r := by
  constructor
  · rintro ⟨f,hf,a,b⟩
    unfold planeError at *
    unfold planeRadius
    rw [← sum_div,sum_sub_distrib]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    linarith only [capture_sum p hf,a,b]
  · intro h
    exact ⟨_,mid_white p,(center_plane p).1.le.trans h,(center_plane p).2.le.trans h⟩

theorem mixture_optimal (p : Principal u v s) (hf : Orthonormal ℝ f) :
    planeError (bisect u v s) u + planeError (bisect u v s) v ≤ planeError f u + planeError f v := by
  rw [(center_plane p).1,(center_plane p).2]
  unfold planeRadius planeError
  rw [← sum_div,sum_sub_distrib]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  linarith only [capture_sum p hf]

theorem orthogonal_mix_split (p : Principal u v (fun _ => 0)) (hm : 0<m) :
    (∀ f, Orthonormal ℝ f → planeError u u + planeError u v ≤
      planeError f u + planeError f v) ∧ planeRadius (m:=m) (fun _ => 0) < planeError u v := by
  have hx : capture u v=0 := by
    simp [capture,real_inner_comm (u _) (v _),p.cross]
  have hu : capture u u=(m:ℝ) := by
    have d (j : Fin m) : (∑ i, ⟪u i,u j⟫_ℝ^2)=1 := by
      rw [sum_eq_single j]
      · rw [real_inner_self_eq_norm_sq,p.left.norm_eq_one,one_pow,one_pow]
      · intro i _ hi
        rw [p.left.2 hi,zero_pow (by decide : 2≠0)]
      · simp
    simp only [capture,d,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  constructor
  · intro f hf
    have := capture_sum p hf
    simp only [sum_const_zero] at this
    simp only [planeError,hx,hu]
    linarith
  · have hn : 0<(m:ℝ) := by exact_mod_cast hm
    simp only [planeError,planeRadius,hx,sub_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith

end
end Relations
