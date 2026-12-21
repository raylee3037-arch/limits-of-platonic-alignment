import PhysicalPrice
/-! End-to-end statement for a nonzero carry, including a stochastic
release on high and low, a bounded private wire, the exact actuator,
and the positive-pair population objective on all actual tags. -/
namespace Suspension
noncomputable section
open Finset
open scoped Classical
variable {G I V A Y : Type} [Fintype I] [Nonempty I] [Fintype Y] {d r p : ℕ}
variable {q : G → Y → Bits d → ℝ} {w : G → Y → ℝ} {answer : I × Bits d → V → A}

theorem dummy_tags (s : HardReading answer q w r) (sep : Function.Injective answer) :
    ∃ q' : G → Y → Bits d → ℝ, ProbePost q' w r ∧ UniformWord q' w ∧
      (∀ g y, 0<w g y → q' g y=q g y) := by
  let a (x : Bits d) := if x=flatWord d then (1:ℝ) else 0
  let u := fun g y => if w g y=0 then a else q g y
  have uf (g y) : 0<w g y → u g y=q g y := fun z => ite_eq_right z.ne'
  refine ⟨u,⟨?_,?_,?_,s.law,s.all⟩,?_,uf⟩
  · intro g y x
    unfold u
    split
    · unfold a
      split <;> norm_num
    exact s.cond g y x
  · intro g y
    unfold u
    split
    · simp [a]
    exact s.prob g y
  · intro g y
    rcases (s.law g y).eq_or_lt with h|h
    · unfold u
      rw [ite_eq_left h.symm]
      exact ⟨{flatWord d},by simp [Nat.one_le_pow],fun x k => by simpa [a] using k⟩
    rw [uf g y h]
    exact hardware_few s sep g y h
  intro g x
  refine Eq.trans ?_ (hardware_prior s g x)
  refine sum_congr rfl ?_
  intro y _
  rcases (s.law g y).eq_or_lt with h|h
  · rw [←h,zero_mul,zero_mul]
  rw [uf g y h]

theorem carry_record_limit [Fintype G] [Nonempty Y] (s : HardReading answer q w r)
    (sep : Function.Injective answer) (hd : 0<d) (c : Bits d → G)
    (good : ParityAligned c q w) (capacity : Fintype.card G≤2^p) :
    d≤r*2^p := by
  obtain ⟨u,v,h,same⟩ := dummy_tags s sep
  have eq : settingShift c u w=settingShift c q w := by
    funext z
    unfold settingShift
    rw [same _ _ z.2.2]
  have t : ParityAligned c u w := by
    unfold ParityAligned
    rw [eq]
    exact good
  exact parity_lower hd v h capacity t

def Worked (answer : I × Bits d → V → A) (p r : ℕ) :=
  ∃ (c : Bits d → Fin (2^p)) (q : Fin (2^p) → I × Bits d → Bits d → ℝ)
    (w : Fin (2^p) → I × Bits d → ℝ),
    Nonempty (HardReading answer q w r) ∧
    (∀ g, (univ.filter fun y => w g y≠0).card≤Fintype.card I*2^(d-r)) ∧
    ParityAligned c q w

theorem physical_iff [Nonempty A] (answer : I × Bits d → V → A)
    (sep : Function.Injective answer) (hd : 0<d) (cap : r≤d) :
    Worked answer p r ↔ d≤r*2^p := by
  constructor
  · rintro ⟨c,q,w,⟨s⟩,_,good⟩
    exact carry_record_limit s sep hd c good (by simp)
  intro h
  obtain ⟨c,q,w,s,_,k,t⟩ := (physical_price answer sep hd cap).mpr h
  exact ⟨c,q,w,s,fun g => (k g).le,t⟩

omit [Nonempty I] in
theorem active_carry_iff [AddGroup I] (code : Bits d ≃ Fin (2^d)) {δ : I}
    (nonzero : δ≠0) (hd : 0<d) (cap : r≤d) :
    Worked (readWord d code δ) p r ↔ d≤r*2^p :=
  physical_iff _ (coupled_carry code nonzero) hd cap

omit [Nonempty I] in
theorem single_probe [AddGroup I] (code : Bits 64 ≃ Fin (2^64)) {δ : I}
    (nonzero : δ≠0) :
    Worked (readWord 64 code δ) 1 32 ∧ ¬Worked (readWord 64 code δ) 1 31 := by
  rw [active_carry_iff code nonzero (by decide) (by decide),
    active_carry_iff code nonzero (by decide) (by decide)]
  decide
end
end Suspension
