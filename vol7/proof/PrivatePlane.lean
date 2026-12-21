import ProductChoice

/-! A stronger private predictor removes every phase-conditional mean.
Each pair of independent devices then has the same error for all rotations. -/
namespace Suspension
noncomputable section
open Align Approx Platonic Finset
open scoped InnerProductSpace
variable {X R : Type} [Fintype X] [Fintype R] {m : ℕ}
variable {a : X → ℝ} {b : R → ℝ} {P : X → X → ℝ} {J : R → R → ℝ}

def PrivateOnly (b : R → ℝ) (f : X × R → Vec m) :=
  ∀ x, ∑ y, b y • f (x,y)=0

theorem dominant_private {ρ k : ℝ} (pa : ∀ i, 0<a i) (pb : ∀ r, 0<b r)
    (ha : ∑ i, a i=1) (h : PositivePairs a P) (v : PositivePairs b J) (hb : ∑ r, b r=1)
    (psd : PSDtable J) (cap : UpperAt b J k) (phase : UpperAt a P ρ) (gap : ρ<k)
    {g : R → Vec m} (attain : Reaches b J k g) :
    let best := FitsLoss (productMass a b) (productPairs P J) (m:=m)
    best (g ∘ Prod.snd) ∧ ∀ f, best f → PrivateOnly b f := by
  have att : Reaches (productMass a b) (productPairs P J) k (g ∘ Prod.snd) :=
    ⟨white_second ha attain.1,fun j => (lift_second h ha J (atCol g j)).trans (attain.2 j)⟩
  have iff := best_iff_reaches (parallel_law h v)
    (ceiling_product pa pb h v hb psd cap phase gap.le le_rfl) att
  refine ⟨(iff _).mpr att,fun f hf x => ?_⟩
  have goal := (iff f).mp hf
  ext j
  let u := atCol f j
  have zero : wt a (leftMean b u)=0 := (first_sum a b u).symm.trans (white_scalar goal.1 j).1
  have bound := product_bound h v hb psd cap u
  have eq : tableScore (productPairs P J) u=k := goal.2 j
  have one : quad (productMass a b) u=1 := (white_scalar goal.1 j).2
  rw [eq,one] at bound
  have z : quad a (leftMean b u)=0 := by
    refine le_antisymm ?_ (sum_nonneg fun i _ => mul_nonneg (pa i).le (sq_nonneg _))
    apply le_of_mul_le_mul_left _ (sub_pos.mpr gap)
    rw [mul_zero]
    linarith [phase _ zero]
  have val := quad_zero pa (leftMean b u) z x
  rw [← EuclideanSpace.inner_basisFun_real (Fin m) (∑ y, b y • f (x,y)) j]
  simp only [sum_inner,real_inner_smul_left,EuclideanSpace.inner_basisFun_real]
  exact val

def jointError (a : X → ℝ) (b : R → ℝ) (f g : X × R → Vec m) (Q : Rotation m) :=
  ∑ x, ∑ u, ∑ v, a x*b u*b v*‖f (x,u)-Q (g (x,v))‖^2

theorem independent_gap (hb : ∑ y, b y=1) {f g : X × R → Vec m}
    (wf : White (productMass a b) f) (wg : White (productMass a b) g)
    (no : PrivateOnly b f) (Q : Rotation m) :
    jointError a b f g Q=2*m := by
  have square (u : X × R → Vec m) (h : White (productMass a b) u) :
      ∑ x, ∑ y, ∑ z, a x*b y*b z*‖u (x,y)‖^2=m := by
    have u' := col_energy h
    rw [Fintype.sum_prod_type] at u'
    simp only [productMass] at u'
    simp only [← sum_mul,← mul_sum,hb,mul_one]
    exact u'
  have second : ∑ x, ∑ y, ∑ z, a x*b y*b z*‖g (x,z)‖^2=m := by
    refine Eq.trans ?_ (square g wg)
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
  have corr (x) : ∑ y, ∑ z, a x*b y*b z*⟪f (x,y),Q (g (x,z))⟫_ℝ=0 := by
    rw [sum_comm]
    refine sum_eq_zero fun z _ => ?_
    have t := congrArg (fun v => ⟪v,Q (g (x,z))⟫_ℝ) (no x)
    simp only [sum_inner,real_inner_smul_left,inner_zero_left] at t
    have q := congrArg (fun r : ℝ => a x*b z*r) t
    simp only [mul_sum,mul_zero] at q
    refine Eq.trans ?_ q
    exact sum_congr rfl fun y _ => by ring
  unfold jointError
  simp only [norm_sub_sq_real,Q.norm_map,mul_add,mul_sub,
    mul_left_comm (a _*b _*b _) 2,sum_sub_distrib,sum_add_distrib,← mul_sum,
    square f wf,second,corr,mul_zero,sub_zero]
  ring

theorem fixed_nonrotation (hb : ∑ y, b y=1) {f g : X × R → Vec m}
    (wf : White (productMass a b) f) (wg : White (productMass a b) g)
    (no : PrivateOnly b f) (hm : 0<m) :
    ¬∃ Q : Rotation m, ∀ x y z, f (x,y)=Q (g (x,z)) := by
  rintro ⟨Q,r⟩
  have e := independent_gap hb wf wg no Q
  have z (x y z) : ‖f (x,y)-Q (g (x,z))‖^2=(0:ℝ) := by rw [r x y z];simp
  simp [jointError,z] at e
  omega

end
end Suspension
