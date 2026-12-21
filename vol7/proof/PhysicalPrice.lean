import PhysicalCode

/-! A constructive release including the high digit. The actuator rule
is a consequence of the column separation, not additional advice. -/
namespace Suspension
noncomputable section
open Finset
open scoped Classical
variable {G I V A : Type} [Fintype I] [Nonempty I] {d r p : ℕ}

def givenPair (I : Type) (H : G → Finset (Fin d)) (g : G) (y : I × Bits d) :=
    cubeLaw (H g) y.2
def showHigh (I : Type) [Fintype I] (H : G → Finset (Fin d)) (g : G) (y : I × Bits d) :=
    tagLawBits (H g) y.2 / Fintype.card I

theorem high_sum (f : Bits d → ℝ) (I : Type) [Fintype I] [Nonempty I] :
    (∑ y : I × Bits d, f y.2 / Fintype.card I)=∑ y, f y := by
  have h : (Fintype.card I:ℝ)≠0 := by positivity
  simp only [Fintype.sum_prod_type,div_eq_mul_inv,← sum_mul,sum_const,
    card_univ,nsmul_eq_mul]
  field_simp

theorem block_device [Nonempty A] (answer : I × Bits d → V → A)
    {H : G → Finset (Fin d)} (size : ∀ g, (H g).card=r) :
    Nonempty (HardReading answer (givenPair I H) (showHigh I H) r) := by
  choose f h using fun g => physical_numbering (I:=I) (H g) (size g)
  let W (g : G) (x : I × Bits d) := (tagAt (H g) x,f g x)
  have cp (g) : Supplies (W g) answer := fun _ _ e => congrArg _ (h g e)
  choose D u using fun g => (supply_iff (W g) answer).mp (cp g)
  let R (g) : ExactRoute answer (I × Bits d) (Fin (2^r)) :=
    { live := fun x z => W g x=z
      total := fun x => ⟨W g x,rfl⟩
      decode := D g
      correct := by
        intro x z e
        rw [← e,u]
        intro v
        rfl }
  refine ⟨⟨fun g x y => if tagAt (H g) x=y then 1 else 0,
    R,?_,?_,?_,?_,fun _ _ _ => cube_nn _ _ _,fun _ _ => cube_mass _ _,?_,?_⟩⟩
  · intro g x y
    split <;> norm_num
  · intro g x
    simp
  · intro g x y k
    refine ⟨f g x,?_⟩
    change (tagAt (H g) x,f g x)=(y,f g x)
    split at k
    next e => rw [e]
    next => linarith
  · rintro g ⟨i,y⟩ x
    have t : (∑ j : I, if tagAt (H g) (j,x)=(i,y) then (1:ℝ) else 0)=
        if readBits (H g) x=y then 1 else 0 := by
      rw [sum_eq_single i]
      · simp [tagAt]
      · intro j _ hji
        simp [tagAt,hji]
      simp
    rw [t,showHigh,givenPair,div_mul_eq_mul_div,release_bayes]
    split <;> ring
  · intro g y
    exact div_nonneg (cube_nn _ _ _) (by positivity)
  · intro g
    exact (high_sum (tagLawBits (H g)) I).trans (cube_mass _ _)

theorem high_live (I : Type) [Fintype I] [Nonempty I] (s : Finset (Fin d)) :
    (univ.filter fun y : I × Bits d => tagLawBits s y.2 / Fintype.card I≠0).card=
       Fintype.card I * 2^(d-s.card) := by
  have a : (Fintype.card I:ℝ)≠0 := by positivity
  have e : (univ.filter fun y : I × Bits d => tagLawBits s y.2 / Fintype.card I≠0)=
      univ ×ˢ (univ.filter fun x => tagLawBits s x≠0) := by
    ext
    simp [a]
  rw [e,card_product,card_univ,tag_count]

theorem high_loss (I : Type) [Fintype I] [Nonempty I]
    (H : G → Finset (Fin d)) (c : Bits d → G) :
    totalResidual c (givenPair I H) (showHigh I H)=
    totalResidual c (fun g => cubeLaw (H g)) (fun g => tagLawBits (H g)) := by
  apply sum_congr rfl
  intro m _
  unfold settingLoss givenPair showHigh
  simp_rw [div_mul_eq_mul_div]
  exact high_sum (fun y => tagLawBits (H (c m)) y*(signal (cubeLaw (H (c m)) y) m)^2) I

theorem physical_price [Nonempty A] (answer : I × Bits d → V → A)
    (sep : Function.Injective answer) (hd : 0<d) (cap : r≤d) :
    (∃ (c : Bits d → Fin (2^p)) (q : Fin (2^p) → I × Bits d → Bits d → ℝ)
       (w : Fin (2^p) → I × Bits d → ℝ),
       Nonempty (HardReading answer q w r) ∧
       (∀ g y, w g y=0 → Few (q g y) (2^r)) ∧
       (∀ g, (univ.filter fun y => w g y≠0).card=Fintype.card I*2^(d-r)) ∧
       ParityAligned c q w) ↔ d≤r*2^p := by
  constructor
  · rintro ⟨c,q,w,⟨s⟩,few,_,good⟩
    exact hardware_lower s sep few hd c good (by simp)
  intro budget
  obtain ⟨H,c,size,_,bound⟩ := coordinate_attains (Fin (2^p)) cap
  obtain ⟨s⟩ := block_device answer size
  have few (g y) : Few (givenPair I H g y) (2^r) := by
    rw [←size g]
    exact cube_few _ _
  have v : ProbePost (givenPair I H) (showHigh I H) r :=
    ⟨s.cond,s.prob,few,s.law,s.all⟩
  refine ⟨c,_,_,⟨s⟩,fun g y _ => few g y,fun g => ?_,?_⟩
  · rw [←size g]
    exact high_live I _
  rw [parity_exact hd v (hardware_prior s),high_loss]
  rw [Fintype.card_fin,Nat.sub_eq_zero_of_le budget,pow_zero] at bound
  linarith

def readWord [AddGroup I] (d : ℕ) (code : Bits d ≃ Fin (2^d)) (δ : I)
    (x : I × Bits d) := readPort δ (x.1,code x.2)

omit [Fintype I] [Nonempty I] in
theorem coupled_carry [AddGroup I] (code : Bits d ≃ Fin (2^d)) {δ : I} (h : δ≠0) :
    Function.Injective (readWord d code δ) := by
  intro x y e
  have a := carry_injective (L:=2^d) (by positivity) h
    (show readPort δ (x.1,code x.2)=readPort δ (y.1,code y.2) from e)
  obtain ⟨i,u⟩ := Prod.mk.inj a
  exact Prod.ext i (code.injective u)
end
end Suspension
