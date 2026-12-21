import Visible

/-! Necessity. Exchange a selected eigenvector for an omitted eigenvector
of the same eigenvalue, then use one nontrivial rational rotation.
Diagonal agreement for these optima forces both evaluations to vanish. -/
namespace Platonic
noncomputable section
open Approx Align Finset
open scoped InnerProductSpace Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n m : ℕ}

def exchange (B : Band E n m) (j : Fin m) (k : Fin n) (a b : ℝ) (l : Fin m) : E :=
  if l=j then a • B.basis (B.take j) + b • B.basis k else B.basis (B.take l)

theorem exchange_orth (B : Band E n m) (j : Fin m) (k : Fin n) (hk : k ∉ univ.image B.take)
    {a b : ℝ} (u : a^2+b^2=1) : Orthonormal ℝ (exchange B j k a b) := by
  have ne (i : Fin m) : B.take i ≠ k := fun h => hk (mem_image.mpr ⟨i,mem_univ _,h⟩)
  have e := orthonormal_iff_ite.mp B.basis.orthonormal
  rw [orthonormal_iff_ite]
  intro i l
  by_cases p : i = j <;> by_cases q : l = j
  · subst i;subst l
    simp only [exchange,↓reduceIte,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,e,ne j,Ne.symm (ne j),mul_zero,mul_one,zero_add,add_zero,← sq,u]
  · subst i
    simp [exchange,q,inner_add_left,real_inner_smul_left,e,Ne.symm (ne l),Ne.symm q]
  · subst l
    simp [exchange,p,inner_add_right,real_inner_smul_right,e,ne]
  · simp [exchange,p,q,e]

theorem exchange_action (B : Band E n m) (j : Fin m) (k : Fin n)
    (e : B.eigen (B.take j) = B.eigen k) (a b : ℝ) (l : Fin m) :
    B.op (exchange B j k a b l) = B.eigen (B.take l) • exchange B j k a b l := by
  unfold exchange
  split
  next h =>
    subst l
    rw [map_add,map_smul,map_smul,B.diagonal,B.diagonal,e,smul_add,smul_comm a,smul_comm b]
  next => exact B.diagonal _

variable {X S : Type} [Fintype X]

/-- The excluded constant mode is assigned below the cutoff. Only the
modes involved in an actual exchange need to be centered. -/
def Clean (d : Native X m) :=
  ∀ k, SplitAt d.band k → d.band.basis k ∈ centered d.p

theorem exchange_optimal (d : Native X m) (c : Clean d)
    (j : Fin m) (k : Fin d.n) (hk : k ∉ univ.image d.band.take)
    (e : d.band.eigen (d.band.take j) = d.band.eigen k)
    {a b : ℝ} (u : a^2+b^2=1) :
    ∃ f, Optimal d f ∧ cols d.p f = exchange d.band j k a b := by
  let t := exchange d.band j k a b
  have o : Orthonormal ℝ t := exchange_orth d.band j k hk u
  have ce (l : Fin m) : d.band.basis (d.band.take l) ∈ centered d.p := by
    change ideal d.band l ∈ _
    rw [d.eigen]
    exact ((white_cols d.pos).mp d.white).2 l
  let f (x : X) := WithLp.toLp 2 (fun l => t l x / √(d.p x))
  have ec : cols d.p f = t := by
    funext l
    ext x
    exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (d.pos x)).ne'
  have w : White d.p f := by
    rw [white_cols d.pos,ec]
    refine ⟨o,fun l => ?_⟩
    dsimp [t,exchange]
    split
    · exact (centered d.p).add_mem ((centered d.p).smul_mem _ (ce j))
        ((centered d.p).smul_mem _ (c k ⟨j,k,hk,e,Or.inr rfl⟩))
    exact ce l
  refine ⟨f,⟨w,fun g hg => ?_⟩,ec⟩
  have cost : positiveCost d.π f - positiveCost d.π d.base = 0 := by
    rw [positive_excess d.pos d.pairs d.action d.white d.eigen w,ec,excess,
      sum_image d.band.take.injective.injOn]
    have he (l : Fin m) : d.band.op (t l) = d.band.eigen (d.band.take l) • t l :=
      exchange_action _ _ _ e _ _ _
    simp only [he,real_inner_smul_left,real_inner_self_eq_norm_sq,o.norm_eq_one,
      one_pow,mul_one,sub_self,mul_zero]
  exact (sub_eq_zero.mp cost).le.trans ((native_attains d).2 g hg)

omit [Fintype X] in
theorem diag_scale (p : X → ℝ) (f : X → Vec m) (x : X) :
    (∑ j, (cols p f j x)^2) = (√(p x))^2 * gram f x x := by
  rw [gram,inner_coords,mul_sum]
  exact sum_congr rfl fun j _ => by
    change (√(p x)*f x j)^2 = _
    rw [mul_pow,sq (f x j)]

theorem exchanged_square (d : Native X m) (c : Clean d) (x : X)
    (h : ∀ f, Optimal d f → gram f x x = gram d.base x x)
    (j : Fin m) (k : Fin d.n) (hk : k ∉ univ.image d.band.take)
    (e : d.band.eigen (d.band.take j) = d.band.eigen k)
    {a b : ℝ} (u : a^2+b^2=1) :
    (a*d.band.basis (d.band.take j) x + b*d.band.basis k x)^2 =
      (d.band.basis (d.band.take j) x)^2 := by
  obtain ⟨f,hf,ef⟩ := exchange_optimal d c j k hk e u
  have hh : ∑ l, ((cols d.p f l x)^2 - (cols d.p d.base l x)^2) = 0 := by
    rw [sum_sub_distrib,diag_scale,diag_scale,h f hf,sub_self]
  rw [ef,← d.eigen,sum_eq_single j] at hh
  · simp only [exchange,↓reduceIte,ideal,Function.comp_apply] at hh
    exact sub_eq_zero.mp hh
  · intro l _ z
    simp [exchange,z,ideal]
  simp

theorem two_exchanges {x y : ℝ} (h : ∀ a b : ℝ, a^2+b^2=1 → (a*x+b*y)^2=x^2) :
    x=0 ∧ y=0 := by
  have s := h 0 1 (by norm_num)
  have t := h (3/5) (4/5) (by norm_num)
  have a : x*y=0 := by linarith only [s,t]
  rcases mul_eq_zero.mp a with e|e
  · subst x;simp at s;exact ⟨rfl,s⟩
  · subst y;simp at s;exact ⟨sq_eq_zero_iff.mp s.symm,rfl⟩

theorem split_forced_zero (d : Native X m) (c : Clean d) (v : S → X)
    (h : ∀ f, Optimal d f → ∀ s, gram f (v s) (v s) = gram d.base (v s) (v s)) :
    Invisible d v := by
  rintro i ⟨j,k,hk,e,hk'⟩ s
  rcases hk' with t|t <;> rw [t]
  · exact (two_exchanges (fun _ _ u => exchanged_square d c _ (fun f hf => h f hf s)
      j k hk e u)).1
  exact (two_exchanges (fun _ _ u => exchanged_square d c _ (fun f hf => h f hf s)
      j k hk e u)).2

theorem frozen_iff (d : Native X m) (c : Clean d) (v : S → X) :
    (∀ f, Optimal d f → gram (f ∘ v) = gram (d.base ∘ v)) ↔ Invisible d v := by
  constructor
  · exact fun h => split_forced_zero d c v fun f hf s => congrFun (congrFun (h f hf) s) s
  exact fun e _ hf => invisible_freezes d v e hf (native_attains d)

theorem coverage_iff (d : Native X m) {v : S → X} (hv : Function.Surjective v) :
    Invisible d v ↔ ∀ i, ¬ SplitAt d.band i := by
  refine ⟨fun a i h => ?_,fun b i h => False.elim (b i h)⟩
  have z : d.band.basis i = 0 := by
    ext x
    obtain ⟨s,rfl⟩ := hv x
    exact a i h s
  exact d.band.basis.orthonormal.ne_zero i z

end
end Platonic
