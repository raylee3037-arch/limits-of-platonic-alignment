import Independent
import Harmonic

/-! A product with an arbitrary private law. No sorted spectral
decomposition of the 180-state product is assumed. -/
namespace Suspension
noncomputable section
open Align Approx Platonic Finset
open scoped InnerProductSpace
variable {X R : Type} [Fintype X] [Fintype R] {m : ℕ}
variable {a : X → ℝ} {b : R → ℝ} {P : X → X → ℝ} {J : R → R → ℝ}

theorem lift_first (law : PositivePairs b J) (hb : ∑ r, b r=1)
    (P : X → X → ℝ) (f : X → ℝ) :
    tableScore (productPairs P J) (f ∘ Prod.fst) = tableScore P f := by
  rw [score_lift]
  have h (x y) : paired J (fun _ => f x) (fun _ => f y)=f x*f y := by
    simp only [paired,← sum_mul,law.marginal,hb,one_mul]
  simp only [Function.comp_apply,h,tableScore,mul_assoc]

theorem lift_second (law : PositivePairs a P) (ha : ∑ x, a x=1)
    (J : R → R → ℝ) (g : R → ℝ) :
    tableScore (productPairs P J) (g ∘ Prod.snd) = tableScore J g := by
  rw [score_lift]
  simp only [Function.comp_apply,← sum_mul,law.marginal,ha,one_mul]
  rfl

theorem white_first (hb : ∑ r, b r=1) {H : X → Vec m} (hw : White a H) :
    White (productMass a b) (H ∘ Prod.fst) := by
  have k (g : X → ℝ) : (∑ s, productMass a b s*g s.1)=∑ x, a x*g x := by
    simp only [productMass,Fintype.sum_prod_type,← sum_mul,← mul_sum,hb,mul_one]
  exact ⟨fun i => (k (fun x => H x i)).trans (hw.1 i),fun i j =>
    (k (fun x => H x i*H x j)).trans (hw.2 i j)⟩

theorem white_second (ha : ∑ x, a x=1) {H : R → Vec m} (hw : White b H) :
    White (productMass a b) (H ∘ Prod.snd) := by
  have k (g : R → ℝ) : (∑ s, productMass a b s*g s.2)=∑ r, b r*g r := by
    simp only [productMass,Fintype.sum_prod_type,mul_assoc,← mul_sum,← sum_mul,ha,one_mul]
  exact ⟨fun i => (k (fun r => H r i)).trans (hw.1 i),fun i j =>
    (k (fun r => H r i*H r j)).trans (hw.2 i j)⟩

theorem slice_sum (hb : ∑ r, b r=1) (a : X → ℝ) (f : X × R → ℝ) :
    (∑ x, a x*sliceCost b f x) = quad (productMass a b) f-quad a (leftMean b f) := by
  rw [first_square]
  have k (x) : sliceCost b f x=quad b (fun r => f (x,r))-(leftMean b f x)^2 :=
    shift_square b hb (fun r => f (x,r))
  simp only [k,mul_sub,sum_sub_distrib,quad]

theorem variance_nonneg (pa : ∀ i, 0<a i) (pb : ∀ r, 0<b r) (hb : ∑ r, b r=1)
    (f : X × R → ℝ) : 0≤quad (productMass a b) f-quad a (leftMean b f) := by
  rw [← slice_sum hb]
  exact sum_nonneg fun i _ => mul_nonneg (pa i).le
    (sum_nonneg fun r _ => mul_nonneg (pb r).le (sq_nonneg _))

theorem no_private {f : X × R → ℝ} (pa : ∀ i, 0<a i) (pb : ∀ r, 0<b r)
    (hb : ∑ r, b r=1) (eq : quad (productMass a b) f-quad a (leftMean b f)=0) (x : X) (y : R) :
    f (x,y)=leftMean b f x := by
  rw [← slice_sum hb] at eq
  have nn (i) : 0≤a i*sliceCost b f i :=
    mul_nonneg (pa i).le (sum_nonneg fun r _ => mul_nonneg (pb r).le (sq_nonneg _))
  have t := (sum_eq_zero_iff_of_nonneg fun i _ => nn i).mp eq x (mem_univ _)
  have z := (mul_eq_zero.mp t).resolve_left (pa x).ne'
  exact sub_eq_zero.mp (quad_zero pb (fun r => f (x,r)-leftMean b f x) z y)

theorem ceiling_product {ρ k z : ℝ} (pa : ∀ i, 0<a i) (pb : ∀ r, 0<b r)
    (h : PositivePairs a P) (v : PositivePairs b J) (hb : ∑ r, b r=1)
    (psd : PSDtable J) (cap : UpperAt b J k) (phase : UpperAt a P ρ)
    (l : ρ≤z) (r : k≤z) :
    UpperAt (productMass a b) (productPairs P J) z := by
  intro f cen
  rw [first_sum] at cen
  have u : 0≤quad a (leftMean b f) :=
    sum_nonneg fun i _ => mul_nonneg (pa i).le (sq_nonneg _)
  linarith [product_bound h v hb psd cap f,phase _ cen,
    mul_le_mul_of_nonneg_right l u,mul_le_mul_of_nonneg_right r (variance_nonneg pa pb hb f)]

theorem dominant_phase {H : X → Vec m} {ρ k : ℝ} (pa : ∀ i, 0<a i) (pb : ∀ r, 0<b r)
    (hw : White a H) (pos : 0<ρ) (h : PositivePairs a (phasePairs a H ρ))
    (v : PositivePairs b J) (hb : ∑ r, b r=1) (psd : PSDtable J) (cap : UpperAt b J k)
    (gap : k<ρ) :
    let best := FitsLoss (productMass a b) (productPairs (phasePairs a H ρ) J) (m:=m)
    best (H ∘ Prod.fst) ∧ ∀ f, best f → Rotates f (H ∘ Prod.fst) := by
  let P := phasePairs a H ρ
  have H0 := phase_cap pa hw pos
  have att : Reaches (productMass a b) (productPairs P J) ρ (H ∘ Prod.fst) :=
    ⟨white_first hb hw,fun j => (lift_first v hb P (atCol H j)).trans ((phase_attains hw ρ).2 j)⟩
  have k := best_iff_reaches (parallel_law h v)
    (ceiling_product pa pb h v hb psd cap H0.1 le_rfl gap.le) att
  refine ⟨(k _).mpr att,fun f fit => ?_⟩
  have goal := (k f).mp fit
  apply white_representation att.1 goal.1
  intro j
  let u := atCol f j
  have zero : wt a (leftMean b u)=0 := (first_sum a b u).symm.trans (white_scalar goal.1 j).1
  have bound := product_bound h v hb psd cap u
  have eq : tableScore (productPairs P J) u=ρ := goal.2 j
  have one : quad (productMass a b) u=1 := (white_scalar goal.1 j).2
  have hh := H0.1 _ zero
  change tableScore (productPairs P J) u ≤ tableScore P _ + _ at bound
  change tableScore P _ ≤ _ at hh
  have q : quad (productMass a b) u-quad a (leftMean b u)=0 := by
    apply le_antisymm _ (variance_nonneg pa pb hb u)
    apply le_of_mul_le_mul_left _ (sub_pos.mpr gap)
    rw [mul_zero]
    linarith [congrArg (fun z => ρ*z) one]
  have t : tableScore P (leftMean b u)=ρ*quad a (leftMean b u) := by
    rw [q,mul_zero,add_zero,eq] at bound
    have g : quad a (leftMean b u)=1 := by linarith
    rw [g,mul_one] at hh ⊢
    exact le_antisymm hh bound
  obtain ⟨c,hc⟩ := H0.2 _ zero t
  exact ⟨c,fun ⟨x,y⟩ => (no_private pa pb hb q x y).trans (hc x)⟩

end
end Suspension
