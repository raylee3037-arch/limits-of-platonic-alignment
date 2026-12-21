import Solution

/-! Even a powerful predictor on a correct task representation cannot
extract detail below the current classes. In the centered space those
class functions are precisely the indicated m-plane. -/
namespace Relations
noncomputable section
open Finset Approx Matrix
open scoped InnerProductSpace Matrix

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ}

def WholeHead (p : Game E F m) (h : Head E F m) :=
  ∀ A B : Ax m, Orth A → Orth B → ∀ z w, h (act A p.u) (act B p.v) z w →
    (∃ M, z=act M p.u) ∧ (∃ N, w=act N p.v)

theorem whole_linear (p : Game E F m) : WholeHead p LinearHead := by
  rintro A B _ _ z w ⟨T,rfl,rfl⟩
  exact ⟨⟨_,act_mul T A p.u⟩,⟨_,act_mul T B p.v⟩⟩

theorem projected_val (x : E) {u : Frame E m} (hu : Orthonormal ℝ u)
    (A : Ax m) (j : Fin m) : value x (act A u j) ≤ unitSum u x := by
  have e : ⟪x,act A u j⟫_ℝ = ∑ i, A j i * ⟪u i,x⟫_ℝ := by
    rw [real_inner_comm,act,sum_inner]
    simp only [real_inner_smul_left]
  unfold value unitSum
  rw [e,← real_inner_self_eq_norm_sq,act_gram hu,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  nlinarith only [sq_nonneg (A j i-⟪u i,x⟫_ℝ)]

theorem action_inner {u : Frame E m} (hu : Orthonormal ℝ u)
    (v : Frame F m) (K : F →ₗ[ℝ] E) {s : Fin m → ℝ}
    (e : ∀ i j, ⟪u i,K (v j)⟫_ℝ=if i=j then s i else 0)
    (a b : ℝ) (A B : Ax m) (i j : Fin m) :
    ⟪u i,nextCue u K a b (act A u j) (act B v j)⟫_ℝ =
      a*A j i + b*s i*B j i := by
  rw [nextCue,inner_add_right,real_inner_smul_right,real_inner_smul_right,proj_left hu]
  have e1 : ⟪u i,act A u j⟫_ℝ=A j i :=
    congrArg (fun M : Ax m => M j i) (coord_act hu A)
  rw [e1,act,map_sum]
  simp [inner_sum,map_smul,real_inner_smul_right,e]
  ring

theorem coord_sum {A : Ax m} (h : Orth A) (i : Fin m) :
    (∑ j, A j i ^2) = 1 := row_orth (orth_transpose h) i

variable (p : Game E F m)

theorem requested_pay {h : Head E F m} (closed : WholeHead p h)
    {f : Frame E m} {g : Frame F m} {z : Frame E m} {w : Frame F m}
    (ok : requested p f g) (use : h f g z w) :
    pay p f g z w ≤ ∑ i, 2*(strength p i)^2 := by
  obtain ⟨⟨A,ha,rfl⟩,⟨B,hb,rfl⟩⟩ := ok
  obtain ⟨⟨M,rfl⟩,⟨N,rfl⟩⟩ := closed A B ha hb _ _ use
  unfold pay
  apply le_trans (sum_le_sum (fun j _ =>
    add_le_add (projected_val _ p.hu M j) (projected_val _ p.hv N j)))
  simp only [unitSum,action_inner p.hu p.v p.K p.angle,
    action_inner p.hv p.u p.L (reverse_angle p),← sum_add_distrib]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  have hh : (∑ j, (strength p i)^2*(A j i^2+B j i^2))=2*(strength p i)^2 := by
    rw [← mul_sum,sum_add_distrib,coord_sum ha,coord_sum hb];ring
  rw [← hh]
  apply sum_le_sum
  intro j _
  have hq := mul_nonneg (mul_nonneg (mul_nonneg p.ha.le p.hb.le) (p.hs i))
    (sq_nonneg (A j i-B j i))
  unfold strength
  nlinarith only [hq]

theorem requested_raw {f : Frame E m} {g : Frame F m} (ok : requested p f g) :
    raw p f g ≤ raw p p.u p.v := by
  obtain ⟨⟨A,ha,rfl⟩,⟨B,hb,rfl⟩⟩ := ok
  have e {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (z : V) (R : Ax m) (u : Frame V m) (j : Fin m) :
      ⟪z,act R u j⟫_ℝ = ∑ i, R j i * ⟪u i,z⟫_ℝ := by
    rw [real_inner_comm,act,sum_inner]
    simp only [real_inner_smul_left]
  rw [reference_raw]
  unfold raw rawRow
  simp only [e,action_inner p.hu p.v p.K p.angle,
    action_inner p.hv p.u p.L (reverse_angle p),← sum_add_distrib]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  have hh : (∑ j, strength p i*(A j i^2+B j i^2))=2*strength p i := by
    rw [← mul_sum,sum_add_distrib,coord_sum ha,coord_sum hb];ring
  rw [← hh]
  apply sum_le_sum
  intro j _
  have hq := mul_nonneg (mul_nonneg p.hb.le (p.hs i)) (sq_nonneg (A j i-B j i))
  unfold strength
  nlinarith only [hq]

end
end Relations
