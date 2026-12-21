import ReleaseBits
import Mathlib.Data.Fintype.EquivFin

/-! Sharp public and private capacities. Each question transcript
selects a set of private coordinates. The exposed choice is deterministic
and reaches the lower bound proved for stochastic posteriors. -/
namespace Suspension
noncomputable section
open Finset
open scoped Classical
variable {d r : ℕ} {G Y : Type} [Fintype G] [Fintype Y]

theorem pack_positions (S : Finset (Fin d)) (cap : r≤d)
    (total : S.card≤r*Fintype.card G) :
    ∃ H : G → Finset (Fin d), (∀ g, (H g).card=r) ∧ ∀ j ∈ S, ∃ g, j∈H g := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le (α:=S) (β:=Fin r × G)
    (by simpa using total)
  let M := fun g => univ.filter fun x : S => (a x).2=g
  let B := fun g => (M g).image Subtype.val
  have few (g) : (B g).card≤r := by
    have inj : Function.Injective (fun x : M g => (a x.val).1) := by
      intro x y h
      exact Subtype.ext (a.injective (Prod.ext h
        (((mem_filter.mp x.property).2).trans (mem_filter.mp y.property).2.symm)))
    exact le_trans card_image_le (by simpa using Fintype.card_le_of_injective _ inj)
  choose H h _ e using fun g =>
    exists_subsuperset_card_eq (subset_univ (B g)) (few g) (by simpa using cap)
  refine ⟨H,e,fun j t => ?_⟩
  let x : S := ⟨j,t⟩
  exact ⟨(a x).2,h _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩)⟩

omit [Fintype G] in
theorem coordinate_post {H : G → Finset (Fin d)} (size : ∀ g, (H g).card=r) :
    ProbePost (fun g => cubeLaw (H g)) (fun g => tagLawBits (H g)) r := by
  refine ⟨fun _ _ _ => cube_nn _ _ _,fun _ _ => cube_mass _ _,?_,
    fun _ _ => cube_nn _ _ _,fun _ => cube_mass _ _⟩
  exact fun g y => by rw [←size g]; exact cube_few _ y

omit [Fintype G] in
theorem choose_group [Nonempty G] {S : Finset (Fin d)} {H : G → Finset (Fin d)}
    (cover : ∀ j ∈ S, ∃ g, j∈H g) :
    ∃ c : Bits d → G, ∀ m, tagLawBits S m=0 →
      ∀ y, signal (cubeLaw (H (c m)) y) m=0 := by
  have a (m : Bits d) : ∃ g, tagLawBits S m=0 → ∀ y, signal (cubeLaw (H g) y) m=0 := by
    by_cases t : ∃ j ∈ S, m j=true
    · obtain ⟨j,jS,l⟩ := t
      obtain ⟨g,hg⟩ := cover j jS
      exact ⟨g,fun _ => hidden_zero hg l⟩
    refine ⟨Classical.arbitrary G,fun q => ?_⟩
    have k : ∀ i, i∉Sᶜ → flatWord d i=m i := by
      intro i h
      have s : i∈S := by simpa using h
      have p : m i≠true := fun u => t ⟨i,s,u⟩
      simp [flatWord,show m i=false by simpa using p]
    rw [tagLawBits,cube_values,ite_eq_left k] at q
    exact False.elim ((by positivity : ((2:ℝ)^Sᶜ.card)⁻¹≠0) q)
  choose c h using a
  exact ⟨c,h⟩

omit [Fintype G] in
theorem covered_cost {c : Bits d → G} {q : G → Y → Bits d → ℝ} {w : G → Y → ℝ}
    (v : ProbePost q w r) (S : Finset (Fin d))
    (zero : ∀ m, tagLawBits S m=0 → ∀ y, signal (q (c m) y) m=0) :
    1+totalResidual c q w≤(2:ℝ)^(d-S.card) := by
  have h (m) : settingLoss c q w m ≤ if tagLawBits S m≠0 then 1 else 0 := by
    split
    · have a := sum_le_sum (s:=univ) fun y _ => mul_le_mul_of_nonneg_left
        (signal_cap (v.nn (c m) y) (v.total _ _) m) (v.pos (c m) y)
      simpa [settingLoss,v.mix] using a
    next t => simp [settingLoss,zero m (not_not.mp t)]
  rw [←settings_full v]
  refine le_trans (sum_le_sum (s:=univ) fun m _ => h m) ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul,tag_count]
  simp

theorem residual_bound [Nonempty Y] {c : Bits d → G}
    {q : G → Y → Bits d → ℝ} {w : G → Y → ℝ} (v : ProbePost q w r) :
    (2:ℝ)^(d-r*Fintype.card G) ≤ 1+totalResidual c q w := by
  by_cases l : r*Fintype.card G≤d
  · apply le_of_mul_le_mul_left _ (by positivity : 0<(2:ℝ)^(r*Fintype.card G))
    rw [←pow_add,Nat.add_sub_of_le l]
    exact probe_floor v c
  have t : 0≤totalResidual c q w := sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (v.pos _ _) (sq_nonneg _)
  rw [Nat.sub_eq_zero_of_le (by omega : d≤r*Fintype.card G),pow_zero]
  linarith

theorem coordinate_attains (G : Type) [Fintype G] [Nonempty G] (cap : r≤d) :
    ∃ (H : G → Finset (Fin d)) (c : Bits d → G), (∀ g, (H g).card=r) ∧
      (∀ g, (univ.filter fun y => tagLawBits (H g) y≠0).card=2^(d-r)) ∧
      1+totalResidual c (fun g => cubeLaw (H g)) (fun g => tagLawBits (H g))=
        (2:ℝ)^(d-r*Fintype.card G) := by
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq (s:=univ (α:=Fin d))
    (n:=min d (r*Fintype.card G)) (by simp)
  obtain ⟨H,sz,cov⟩ := pack_positions S cap (G:=G) (by rw [hs]; exact min_le_right _ _)
  obtain ⟨c,t⟩ := choose_group cov
  have m := coordinate_post sz
  refine ⟨H,c,sz,fun g => ?_,le_antisymm ?_ (residual_bound m)⟩
  · rw [tag_count,sz]
  have h := covered_cost (c:=c) m S t
  rwa [hs,show d-min d (r*Fintype.card G)=d-r*Fintype.card G by omega] at h
end
end Suspension
