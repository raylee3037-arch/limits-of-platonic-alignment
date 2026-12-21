import Mixture
import Mathlib.Logic.Equiv.Fin.Basic

/-! A sharp witness. Output h(a) and t(j) h(a). The first half is shared
and the second half has mean zero at every context. -/
namespace Align
noncomputable section
open Finset WithLp
variable {C J : Type} {m : ℕ}

def doubled (h : C → Vec m) (t : J → Vec 1) (x : C × J) : Vec (m+m) :=
  toLp 2 ((Sum.elim (fun i => h x.1 i) (fun i => h x.1 i * t x.2 0)) ∘
    (finSumFinEquiv (m := m) (n := m)).symm)

theorem doubled_first (h : C → Vec m) (t : J → Vec 1) (x : C × J) (i : Fin m) :
    doubled h t x (finSumFinEquiv (Sum.inl i)) = h x.1 i := by
  simp only [doubled,ofLp_toLp,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl]

theorem doubled_last (h : C → Vec m) (t : J → Vec 1) (x : C × J) (i : Fin m) :
    doubled h t x (finSumFinEquiv (Sum.inr i)) = h x.1 i * t x.2 0 := by
  simp only [doubled,ofLp_toLp,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr]

variable [Fintype C] [Fintype J] {w : C → ℝ} {r : J → ℝ}

theorem product_avg (w : C → ℝ) (r : J → ℝ) (u : C → ℝ) (v : J → ℝ) :
    (∑ x : C × J, marginal w (fun _ => r) x * (u x.1 * v x.2)) =
      (∑ a, w a * u a) * (∑ j, r j * v j) := by
  rw [Fintype.sum_prod_type,Fintype.sum_mul_sum]
  simp only [marginal,mul_comm,mul_left_comm]

theorem first_avg (w : C → ℝ) (hr : Weights r) (u : C → ℝ) :
    (∑ x : C × J, marginal w (fun _ => r) x * u x.1) = ∑ a, w a * u a := by
  simpa only [mul_one,hr.total] using product_avg w r u (fun _ => 1)

theorem doubled_white (hr : Weights r) {h : C → Vec m} {t : J → Vec 1}
    (hh : White w h) (ht : White r t) :
    White (marginal w (fun _ => r)) (doubled h t) := by
  let e : Fin m ⊕ Fin m ≃ Fin (m+m) := finSumFinEquiv
  constructor
  · intro i
    obtain ⟨a|a,rfl⟩ := e.surjective i
    · simp only [e,doubled_first]
      exact (first_avg w hr (fun c => h c a)).trans (hh.1 a)
    · simp only [e,doubled_last]
      rw [product_avg w r (fun c => h c a) (fun j => t j 0),hh.1,zero_mul]
  intro i j
  obtain ⟨a|a,rfl⟩ := e.surjective i <;> obtain ⟨b|b,rfl⟩ := e.surjective j
  · simp only [e.injective.eq_iff,Sum.inl.injEq]
    simp only [e,doubled_first]
    exact (first_avg w hr (fun c => h c a * h c b)).trans (hh.2 a b)
  · simp only [e.injective.eq_iff,reduceCtorEq,ite_false]
    simp only [e,doubled_first,doubled_last,← mul_assoc (h _ a) (h _ b)]
    rw [product_avg w r (fun c => h c a * h c b) (fun j => t j 0),ht.1,mul_zero]
  · simp only [e.injective.eq_iff,reduceCtorEq,ite_false]
    simp only [e,doubled_first,doubled_last,mul_right_comm (h _ a) (t _ 0) (h _ b)]
    rw [product_avg w r (fun c => h c a * h c b) (fun j => t j 0),ht.1,mul_zero]
  · simp only [e.injective.eq_iff,Sum.inr.injEq]
    simp only [e,doubled_last,mul_mul_mul_comm (h _ a) (t _ 0) (h _ b) (t _ 0)]
    rw [product_avg w r (fun c => h c a * h c b) (fun j => t j 0 * t j 0),
      hh.2,ht.2]
    simp

omit [Fintype C] [Fintype J] in
theorem doubled_gap (h : C → Vec m) (t : J → Vec 1) (c : C) (j k : J) :
    ‖doubled h t (c,j) - doubled h t (c,k)‖^2 = ‖h c‖^2 * ‖t j - t k‖^2 := by
  let e : Fin m ⊕ Fin m ≃ Fin (m+m) := finSumFinEquiv
  simp only [← real_inner_self_eq_norm_sq,inner_coords,PiLp.sub_apply]
  rw [← e.sum_comp,Fintype.sum_sum_type]
  simp only [e,doubled_first,doubled_last,sub_self,zero_mul,sum_const_zero,zero_add,
    Fin.sum_univ_one,sum_mul]
  apply sum_congr rfl
  intro i _
  ring

theorem doubled_error (hr : Weights r) {h : C → Vec m} {t : J → Vec 1}
    (hh : White w h) (ht : White r t) :
    (∑ c, w c * ∑ j, r j * ∑ k, r k *
      ‖doubled h t (c,j) - doubled h t (c,k)‖^2) = 2*m := by
  have ind : (∑ j, r j * ∑ k, r k * ‖t j - t k‖^2) = 2 := by
    rw [show (∑ j, r j * ∑ k, r k * ‖t j - t k‖^2) =
        ∑ j, r j * ∑ k, r k * ‖t k - t j‖^2 from by
      apply sum_congr rfl; intro j _
      congr 1
      apply sum_congr rfl; intro k _
      rw [norm_sub_rev]]
    simpa using independent_loss hr.total hr.total ht ht (LinearIsometryEquiv.refl ℝ _)
  have per (c : C) : (∑ j, r j * ∑ k, r k *
      ‖doubled h t (c,j) - doubled h t (c,k)‖^2) = 2*‖h c‖^2 := by
    simp only [doubled_gap,mul_left_comm (r _) (‖h c‖^2),← mul_sum,ind,mul_comm _ (2:ℝ)]
  simp only [per,mul_left_comm (w _) 2,← mul_sum,white_energy hh]

end
end Align
