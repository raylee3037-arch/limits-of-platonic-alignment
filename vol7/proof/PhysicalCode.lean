import ParityAlignment
import Actions

/-! Include an arbitrary fresh high symbol. The channel may mix it with
the low word. The physical actuator sees the public and private symbols
but must give the right answers for every future input. -/
namespace Suspension
noncomputable section
open Finset
open scoped Classical
variable {G I V A Y : Type} [Fintype I] [Fintype Y] {d r p : ℕ}

structure HardReading (answer : I × Bits d → V → A)
    (q : G → Y → Bits d → ℝ) (w : G → Y → ℝ) (r : ℕ) where
  emit : G → I × Bits d → Y → ℝ
  device : ∀ _ : G, ExactRoute answer Y (Fin (2^r))
  nn : ∀ g x y, 0≤emit g x y
  mass : ∀ g x, ∑ y, emit g x y=1
  active : ∀ g x y, 0<emit g x y → ∃ s, (device g).live x (y,s)
  link : ∀ g y x, w g y * q g y x =
    (∑ i : I, emit g (i,x) y) * ((2:ℝ)^d)⁻¹ / Fintype.card I
  cond : ∀ g y x, 0≤q g y x
  prob : ∀ g y, ∑ x, q g y x=1
  law : ∀ g y, 0≤w g y
  all : ∀ g, ∑ y, w g y=1

variable {q : G → Y → Bits d → ℝ} {w : G → Y → ℝ} {answer : I × Bits d → V → A}

theorem hardware_prior [Nonempty I] (s : HardReading answer q w r) : UniformWord q w := by
  intro g x
  have hi : (Fintype.card I:ℝ)≠0 := by positivity
  simp only [s.link,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  simp only [s.mass,sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem hardware_few (s : HardReading answer q w r)
    (sep : Function.Injective answer) (g : G) (y : Y) (pos : 0<w g y) :
    Few (q g y) (2^r) := by
  rw [←Fintype.card_fin (2^r)]
  refine few_from_route (s.device g) sep Prod.snd y _ ?_
  intro x nx
  have h : 0<w g y*q g y x := mul_pos pos (lt_of_le_of_ne (s.cond _ _ _) (Ne.symm nx))
  rw [s.link] at h
  have k : ∃ i : I, 0<s.emit g (i,x) y := by
    by_contra! n
    have z (i) := le_antisymm (n i) (s.nn g (i,x) y)
    simp [z] at h
  obtain ⟨i,e⟩ := k
  obtain ⟨t,a⟩ := s.active g (i,x) y e
  exact ⟨(i,x),t,rfl,a⟩

/-- A dummy singleton posterior at a tag which is never emitted does
not cost a slot. Its support is an input convention in this theorem. -/
theorem hardware_lower [Fintype G] [Nonempty I] [Nonempty Y]
    (s : HardReading answer q w r) (sep : Function.Injective answer)
    (unused : ∀ g y, w g y=0 → Few (q g y) (2^r))
    (hd : 0<d) (c : Bits d → G) (good : ParityAligned c q w)
    (capacity : Fintype.card G≤2^p) : d≤r*2^p := by
  have v : ProbePost q w r := by
    refine ⟨s.cond,s.prob,fun g y => ?_,s.law,s.all⟩
    rcases (s.law g y).eq_or_lt with h|h
    · exact unused g y h.symm
    exact hardware_few s sep g y h
  exact parity_lower hd v (hardware_prior s) capacity good

def tagAt (s : Finset (Fin d)) (x : I × Bits d) := (x.1,readBits s x.2)
def blockSize (s : Finset (Fin d)) (x : Bits d) :=
  univ.filter fun z => cubeLaw s (readBits s x) z≠0

theorem own_block (s : Finset (Fin d)) (x : Bits d) : x ∈ blockSize s x := by
  have h := release_bayes s x (readBits s x)
  rw [ite_eq_left rfl] at h
  apply mem_filter.mpr
  refine ⟨mem_univ _,fun z => ?_⟩
  rw [z,mul_zero] at h
  exact (by positivity : (0:ℝ)<((2:ℝ)^d)⁻¹).ne h

theorem local_numbers (s : Finset (Fin d)) (size : s.card=r) :
    ∃ f : Bits d → Fin (2^r), Function.Injective (fun x => (readBits s x,f x)) := by
  let D (y) := univ.filter fun z => cubeLaw s y z≠0
  have k (y) : Fintype.card (D y)=2^r := by
    rw [Fintype.card_coe]
    exact (cube_count s y).trans (by rw [size])
  let e (y) := Fintype.equivFinOfCardEq (k y)
  let f := fun x => e (readBits s x) ⟨x,own_block s x⟩
  have aux (y) (u v : D y) : e y u=e y v → u.val=v.val :=
    fun h => congrArg Subtype.val ((e y).injective h)
  refine ⟨f,fun x z h => ?_⟩
  obtain ⟨t,w⟩ := Prod.mk.inj h
  have claim (y y') (x z : Bits d) (hx : x∈D y) (hz : z∈D y') (eq : y=y')
      (p : e y ⟨x,hx⟩=e y' ⟨z,hz⟩) : x=z := by
    subst y'
    exact aux y _ _ p
  exact claim _ _ _ _ (own_block s x) (own_block s z) t w

omit [Fintype I] in
theorem physical_numbering (s : Finset (Fin d)) (size : s.card=r) :
    ∃ f : I × Bits d → Fin (2^r),
      Function.Injective (fun x => (tagAt s x,f x)) := by
  obtain ⟨f,h⟩ := local_numbers s size
  refine ⟨fun x => f x.2,fun x y k => ?_⟩
  obtain ⟨a,b⟩ := Prod.mk.inj k
  obtain ⟨t,u⟩ := Prod.mk.inj a
  exact Prod.ext t (h (Prod.ext u b))
end
end Suspension
