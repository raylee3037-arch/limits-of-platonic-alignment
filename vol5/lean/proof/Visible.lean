import Spectrum
import Orbits

/-! Sufficiency of invisibility. An equality case of Bessel determines
a projection on every forced axis. Off the partially split level, the
axis is forced even if the threshold is placed at a spectral endpoint. -/
namespace Platonic
noncomputable section
open Approx Align Finset
open scoped InnerProductSpace Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n m : ℕ}

def SplitAt (B : Band E n m) (i : Fin n) : Prop :=
  ∃ j : Fin m, ∃ k ∉ univ.image B.take,
    B.eigen (B.take j) = B.eigen k ∧ (i = B.take j ∨ i = k)

def mark (B : Band E n m) (i : Fin n) : ℝ :=
  if i ∈ univ.image B.take then 1 else 0

theorem forced_power (B : Band E n m) {u : Fin m → E}
    (hu : Orthonormal ℝ u) (h : TopCondition B u) (i : Fin n)
    (a : ¬ SplitAt B i) : powerAt B u i = mark B i := by
  have sm : ∑ l, mark B l = (m:ℝ) := by
    unfold mark
    rw [← sum_filter]
    simp [card_image_of_injective _ B.take.injective]
  by_cases b : i ∈ univ.image B.take
  · rcases (B.band i b).1.eq_or_lt with e'|gt
    case inr => simp [mark,b,(h i).1 gt]
    have dom : ∀ l, powerAt B u l ≤ mark B l := by
      intro l
      unfold mark
      split
      · exact (power_range B hu l).2
      next c =>
        have x : B.eigen l ≤ B.inside := (B.rest l c).2.trans B.gap
        rcases x.eq_or_lt with e|lt
        · obtain ⟨j,_,hj⟩ := mem_image.mp b
          exact False.elim (a ⟨j,l,c,by rw [hj,← e',e],Or.inl hj.symm⟩)
        exact ((h l).2 lt).le
    have hz : ∑ l, (mark B l - powerAt B u l) = 0 := by
      rw [sum_sub_distrib,sm,power_total B hu,sub_self]
    exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun l _ => sub_nonneg.mpr (dom l))).mp hz i (mem_univ _))).symm
  have le : B.eigen i ≤ B.inside := (B.rest i b).2.trans B.gap
  rcases le.eq_or_lt with e|lt
  · have dom : ∀ l, mark B l ≤ powerAt B u l := by
      intro l
      unfold mark
      split
      next c =>
        rcases (B.band l c).1.eq_or_lt with e'|gt
        · obtain ⟨j,_,hj⟩ := mem_image.mp c
          exact False.elim (a ⟨j,i,b,by rw [hj,← e',e],Or.inr rfl⟩)
        exact ((h l).1 gt).ge
      · exact (power_range B hu l).1
    have hz : ∑ l, (powerAt B u l - mark B l) = 0 := by
      rw [sum_sub_distrib,power_total B hu,sm,sub_self]
    exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun l _ => sub_nonneg.mpr (dom l))).mp hz i (mem_univ _))
  simp [mark,b,(h i).2 lt]

def proj (u : Fin m → E) (x : E) : E := ∑ j, ⟪x,u j⟫_ℝ • u j

theorem proj_square {u : Fin m → E} (hu : Orthonormal ℝ u) (x : E) :
    ‖proj u x‖^2 = ∑ j, ⟪x,u j⟫_ℝ^2 := by
  unfold proj
  rw [← real_inner_self_eq_norm_sq,hu.inner_sum]
  simp [sq]

theorem proj_full (B : Band E n m) {u : Fin m → E} (hu : Orthonormal ℝ u) (i : Fin n) :
    powerAt B u i = 1 → proj u (B.basis i) = B.basis i := by
  intro h
  have a : ⟪proj u (B.basis i),B.basis i⟫_ℝ = powerAt B u i := by
    rw [real_inner_comm]
    simp only [proj,inner_sum,real_inner_smul_right,powerAt,sq]
  have b : ‖proj u (B.basis i) - B.basis i‖^2 = 0 := by
    rw [norm_sub_sq_real,proj_square hu,← powerAt,a,h,B.basis.orthonormal.norm_eq_one]
    norm_num
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp b))

theorem proj_empty (B : Band E n m) {u : Fin m → E} (hu : Orthonormal ℝ u) (i : Fin n) :
    powerAt B u i = 0 → proj u (B.basis i) = 0 := by
  intro h
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [proj_square hu]
  exact h

theorem proj_expand (B : Band E n m) (u : Fin m → E) (x : E) :
    proj u x = ∑ i, ⟪B.basis i,x⟫_ℝ • proj u (B.basis i) := by
  conv_lhs => arg 2;rw [← B.basis.sum_repr' x]
  simp only [proj,sum_inner,real_inner_smul_left,sum_smul,smul_sum,smul_smul]
  rw [sum_comm]

theorem proj_equal (B : Band E n m) {u v : Fin m → E} (hu : Orthonormal ℝ u)
    (hv : Orthonormal ℝ v) (a : TopCondition B u) (b : TopCondition B v)
    (x : E) (e : ∀ i, SplitAt B i → ⟪B.basis i,x⟫_ℝ = 0) :
    proj u x = proj v x := by
  rw [proj_expand B u,proj_expand B v]
  apply sum_congr rfl
  intro i _
  by_cases h : SplitAt B i
  · rw [e i h,zero_smul,zero_smul]
  have f := forced_power B hu a i h
  have g := forced_power B hv b i h
  unfold mark at f g
  split at f
  next t =>
    rw [ite_eq_left t] at g
    rw [proj_full B hu i f,proj_full B hv i g]
  next t =>
    simp only [t,↓reduceIte] at g
    rw [proj_empty B hu i f,proj_empty B hv i g]

variable {S X : Type} [Fintype X]

def Invisible (d : Native X m) (v : S → X) :=
  ∀ i, SplitAt d.band i → ∀ s, d.band.basis i (v s) = 0

theorem scaled_gram (p : X → ℝ) (f : X → Vec m) (x y : X) :
    ⟪proj (cols p f) (EuclideanSpace.basisFun X ℝ x),EuclideanSpace.basisFun X ℝ y⟫_ℝ =
      (√(p x) * √(p y)) * gram f x y := by
  simp only [proj,sum_inner,real_inner_smul_left,
    EuclideanSpace.inner_basisFun_real,gram]
  rw [inner_coords (f x),mul_sum]
  apply sum_congr rfl
  intro j _
  rw [real_inner_comm,EuclideanSpace.inner_basisFun_real]
  change (√(p x) * f x j) * (√(p y) * f y j) = _
  ring

theorem invisible_freezes (d : Native X m) (v : S → X) (e : Invisible d v)
    {f g : X → Vec m} (a : Optimal d f) (b : Optimal d g) :
    gram (f ∘ v) = gram (g ∘ v) := by
  funext s t
  have i := proj_equal d.band ((white_cols d.pos).mp a.1).1 ((white_cols d.pos).mp b.1).1
    ((native_iff d _).mp a).2 ((native_iff d _).mp b).2
    (EuclideanSpace.basisFun X ℝ (v s))
    (fun j hj => by rw [EuclideanSpace.inner_basisFun_real,e j hj])
  have h := congrArg (fun y => ⟪y,EuclideanSpace.basisFun X ℝ (v t)⟫_ℝ) i
  simp only [scaled_gram] at h
  exact mul_left_cancel₀ (mul_ne_zero (Real.sqrt_pos.mpr (d.pos _)).ne'
    (Real.sqrt_pos.mpr (d.pos _)).ne') h

end
end Platonic
