import Separation
import Population

/-! Check the strict criterion directly for 010's positive-pair
population loss. The candidate shared eigenmodes need not be the modes
initially selected in a native spectral certificate. -/
namespace Suspension
noncomputable section
open Finset Approx Align Platonic
open scoped InnerProductSpace Classical
variable {m : ℕ} {X : Type} [Fintype X]

def Admissible (d : Native X m) := {f : X → Vec m // White d.p f}
def gain (d : Native X m) (f : Admissible d) :=
  ∑ j, ⟪d.band.op (cols d.p f.val j), cols d.p f.val j⟫_ℝ
def outside (d : Native X m) (a : Fin m ↪ Fin d.n) (f : Admissible d) :=
  ∑ i ∈ (univ.image a)ᶜ, powerAt d.band (cols d.p f.val) i

theorem gain_iff (d : Native X m) (f : Admissible d) :
    Wins (gain d) f ↔ Optimal d f.val := by
  have t (u : Admissible d) : positiveCost d.π u.val = 2*m-2*gain d u :=
    positive_cost_eq d.pos d.pairs d.action u.property
  constructor
  · intro h
    refine ⟨f.property,fun g hg => ?_⟩
    let w : Admissible d := ⟨g,hg⟩
    change positiveCost d.π f.val ≤ positiveCost d.π w.val
    linarith only [t f,t w,h w]
  · intro h g
    linarith only [t f,t g,h.2 g.val g.property]

theorem eigen_output (d : Native X m) (a : Fin m ↪ Fin d.n)
    (c : ∀ j, d.band.basis (a j) ∈ centered d.p) :
    ∃ f : Admissible d, cols d.p f.val = d.band.basis ∘ a ∧
      gain d f = ∑ j, d.band.eigen (a j) := by
  let u := d.band.basis ∘ a
  have o : Orthonormal ℝ u := d.band.basis.orthonormal.comp a a.injective
  let f (x : X) := WithLp.toLp 2 (fun j => u j x / √(d.p x))
  have e : cols d.p f = u := by
    funext j
    ext x
    exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (d.pos x)).ne'
  have h : White d.p f := (white_cols d.pos).mpr (by rw [e];exact ⟨o,c⟩)
  refine ⟨⟨f,h⟩,e,?_⟩
  change (∑ j, ⟪d.band.op (cols d.p f j), cols d.p f j⟫_ℝ) = _
  rw [e]
  simp only [u,Function.comp_apply,d.band.diagonal,real_inner_smul_left,
    real_inner_self_eq_norm_sq,d.band.basis.orthonormal.norm_eq_one,one_pow,mul_one]

theorem new_index {n : ℕ} (a : Fin m ↪ Fin n) (j : Fin m) (k : Fin n)
    (hk : k ∉ univ.image a) :
    ∃ t : Fin m ↪ Fin n, t j=k ∧ ∀ i, i≠j → t i=a i := by
  have g (i) : a i ≠ k := fun h => hk (mem_image.mpr ⟨i,mem_univ _,h⟩)
  let t := fun i => if i=j then k else a i
  have inj : Function.Injective t := by
    intro x y e
    by_cases p : x=j <;> by_cases q : y=j
    · exact p.trans q.symm
    · exact False.elim (g y (by simpa only [t,ite_eq_left p,ite_eq_right q] using e.symm))
    · exact False.elim (g x (by simpa only [t,ite_eq_right p,ite_eq_left q] using e))
    · exact a.injective (by simpa only [t,ite_eq_right p,ite_eq_right q] using e)
  exact ⟨⟨t,inj⟩,ite_eq_left rfl,fun _ h => ite_eq_right h⟩

structure Plane (d : Native X m) (a : Fin m ↪ Fin d.n) (ρ κ : ℝ) : Prop where
  pos : 0<m
  centeredA : ∀ j, d.band.basis (a j) ∈ centered d.p
  value : ∀ j, d.band.eigen (a j)=ρ
  rest : ∀ i, i ∉ univ.image a → d.band.eigen i ≤ κ
  rival : ∃ k, k ∉ univ.image a ∧ d.band.basis k ∈ centered d.p ∧ d.band.eigen k=κ

theorem from_plane {d : Native X m} {a : Fin m ↪ Fin d.n} {ρ κ : ℝ}
    (h : Plane d a ρ κ) : SplitBound (gain d) (outside d a) m ρ κ := by
  refine ⟨⟨⟨d.base,d.white⟩,(gain_iff _ _).mpr (native_attains d)⟩,?_,?_,?_,?_⟩
  · obtain ⟨f,_,e⟩ := eigen_output d a h.centeredA
    refine ⟨f,?_⟩
    simpa [h.value] using e
  · intro f
    exact sum_nonneg fun i _ => (power_range d.band ((white_cols d.pos).mp f.property).1 i).1
  · intro f
    let u := cols d.p f.val
    have o : Orthonormal ℝ u := ((white_cols d.pos).mp f.property).1
    let P := powerAt d.band u
    let s := univ.image a
    have mass : (∑ i ∈ s, P i) = m-outside d a f := by
      apply eq_sub_of_add_eq
      exact (sum_add_sum_compl s P).trans (power_total d.band o)
    have same : (∑ i ∈ s, d.band.eigen i*P i) = (m-outside d a f)*ρ := by
      rw [← mass,sum_mul]
      apply sum_congr rfl
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      rw [h.value,mul_comm]
    change (∑ j, ⟪d.band.op (u j),u j⟫_ℝ) ≤ _
    rw [trace_expand]
    change (∑ i, d.band.eigen i * P i) ≤ _
    rw [← sum_add_sum_compl s,same]
    apply add_le_add_right
    change (∑ i ∈ sᶜ, d.band.eigen i*P i) ≤ (∑ i ∈ sᶜ, P i)*κ
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (h.rest i (mem_compl.mp hi)) (power_range _ o i).1
  · let j : Fin m := ⟨0,h.pos⟩
    obtain ⟨k,hk,ck,vk⟩ := h.rival
    obtain ⟨t,eq,other⟩ := new_index a j k hk
    have cent (i) : d.band.basis (t i) ∈ centered d.p := by
      by_cases e : i=j
      · rw [e,eq]
        exact ck
      rw [other i e]
      exact h.centeredA _
    obtain ⟨g,cols_g,cg⟩ := eigen_output d t cent
    refine ⟨g,?_,?_⟩
    · have full : powerAt d.band (cols d.p g.val) k = 1 := by
        rw [cols_g,powerAt]
        have orth := orthonormal_iff_ite.mp d.band.basis.orthonormal
        rw [← eq]
        simp [orth]
      apply lt_of_lt_of_le (show 0 < powerAt d.band (cols d.p g.val) k by rw [full];norm_num)
      exact single_le_sum (fun i _ => (power_range d.band ((white_cols d.pos).mp g.property).1 i).1)
        (mem_compl.mpr hk)
    · have val (i) : d.band.eigen (t i) = ρ + if i=j then κ-ρ else 0 := by
        by_cases e : i=j
        · rw [e,eq,vk,ite_eq_left rfl];ring
        rw [other i e,h.value,ite_eq_right e,add_zero]
      rw [cg]
      simp [val,sum_add_distrib]
      linarith

theorem optimizer_iff {d : Native X m} {a : Fin m ↪ Fin d.n} {ρ κ : ℝ}
    (h : Plane d a ρ κ) :
    (∀ f : Admissible d, Optimal d f.val → outside d a f=0) ↔ κ<ρ := by
  simp only [← gain_iff]
  exact exact_gap (from_plane h)

end
end Suspension
