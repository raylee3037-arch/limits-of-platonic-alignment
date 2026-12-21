import Recovery
import Mathlib.Logic.Relation

/-! Both requests can follow the same irreversible write. Letters of the
public alphabet need not all occur. Private capacity is counted on the
entire support of a public letter. X is the support of the answer pair. -/
namespace Relations
noncomputable section
open Finset
open scoped Classical

variable {X Y I J : Type} [Fintype X] {M : ℕ}

def EdgeLink (l : X → I) (r : X → J) (x z : X) : Prop :=
  l x=l z ∨ r x=r z

abbrev InPart (l : X → I) (r : X → J) := Relation.EqvGen (EdgeLink l r)

def rowMass (l : X → I) (p : X → ℝ) (x : X) :=
  ∑ w, if l w=l x then p w else 0

def SafeRow (l : X → I) (p : X → ℝ) (k : Y → X → ℝ) :=
  ∀ y x, k y x * rowMass l p x = rowMass l (fun z => p z*k y z) x

theorem rows_constant {l : X → I} {p : X → ℝ} {k : Y → X → ℝ}
    (hp : ∀ x, 0<p x) :
    SafeRow l p k ↔ ∀ y x z, l x=l z → k y x=k y z := by
  constructor
  · intro h y x z e
    have a : 0<rowMass l p x := by
      apply sum_pos'
      · intro i _
        split
        · exact (hp i).le
        · exact le_rfl
      · exact ⟨x,mem_univ _,by simp [hp x]⟩
    apply mul_right_cancel₀ a.ne'
    have q := h y x
    simpa only [rowMass,e] using q.trans (by
      simpa only [rowMass,e] using (h y z).symm :
        rowMass l (fun w => p w*k y w) x=k y z*rowMass l p x)
  · intro h y x
    rw [rowMass,rowMass,mul_sum]
    apply sum_congr rfl
    intro z _
    split
    · rename_i a
      rw [h y z x a,mul_comm]
    · rw [mul_zero]

omit [Fintype X] in
theorem propagate_parts {l : X → I} {r : X → J} {u : X → Y}
    (h : ∀ x z, EdgeLink l r x z → u x=u z) {x z}
    (e : InPart l r x z) : u x=u z := by
  induction e with
  | rel a b e => exact h a b e
  | refl => rfl
  | symm _ _ _ a => exact a.symm
  | trans _ _ _ _ _ a b => exact a.trans b

theorem two_rows {l : X → I} {r : X → J} {p : X → ℝ} {k : Y → X → ℝ}
    (hp : ∀ x, 0<p x) :
    SafeRow l p k ∧ SafeRow r p k ↔ ∀ y x z, InPart l r x z → k y x=k y z := by
  rw [rows_constant hp,rows_constant hp]
  constructor
  · rintro ⟨a,b⟩ y x z e
    exact propagate_parts (u:=k y) (fun i j t => t.elim (a y i j) (b y i j)) e
  · intro h
    exact ⟨fun y x z e => h y x z (.rel _ _ (.inl e)),fun y x z e => h y x z (.rel _ _ (.inr e))⟩

def PartPack (l : X → I) (r : X → J) (Y : Type) (M : ℕ) :=
    ∃ c : X → Y, (∀ x z, InPart l r x z → c x=c z) ∧
       ∀ y, Fintype.card {x // c x=y} ≤ M

def FullAt (l : X → I) (r : X → J) (k : Y → X → ℝ) (x : X) (y : Y) :=
  ∀ z, InPart l r x z → 0<k y z

theorem pack_full {l : X → I} {r : X → J} {k : Y → X → ℝ}
    (cap : Slots k M) (full : ∀ x, ∃ y, FullAt l r k x y) : PartPack l r Y M := by
  let pred : X → {v : Y → Prop // ∃ y, v y} := fun x => ⟨FullAt l r k x,full x⟩
  let pick : {v : Y → Prop // ∃ y, v y} → Y := fun v => Classical.choose v.2
  let c (x : X) := pick (pred x)
  refine ⟨c,?_,?_⟩
  · intro x z e
    apply congrArg pick
    apply Subtype.ext
    funext y
    apply propext
    constructor
    · intro h w a
      exact h w (.trans _ _ _ e a)
    · intro h w a
      exact h w (.trans _ _ _ (.symm _ _ e) a)
  · intro y
    have ok (x : X) : FullAt l r k x (c x) := Classical.choose_spec (full x)
    let f : {x // c x=y} → Cell k y := fun x =>
      ⟨x.val,by simpa only [x.property] using ok x.val x.val (.refl _)⟩
    have inj : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun u : Cell k y => u.val) e)
    exact (Fintype.card_le_of_injective f inj).trans (cap y)

def BankExists (l : X → I) (r : X → J) (p : X → ℝ) (Y : Type) [Fintype Y]
    (M : ℕ) : Prop :=
  ∃ k : Y → X → ℝ, (∀ y x, 0≤k y x) ∧ (∀ x, ∑ y,k y x = 1) ∧
    SafeRow l p k ∧ SafeRow r p k ∧ Slots k M

theorem bank_iff_pack [Fintype Y] {l : X → I} {r : X → J} {p : X → ℝ}
    (hp : ∀ x, 0<p x) : BankExists l r p Y M ↔ PartPack l r Y M := by
  constructor
  · rintro ⟨k,_,h,pl,pr,cap⟩
    apply pack_full cap
    intro x
    have some : ∃ y, 0<k y x := by
      by_contra! e
      have w := sum_nonpos (s:=univ) (fun y _ => e y)
      rw [h] at w
      exact one_pos.not_ge w
    obtain ⟨y,hy⟩ := some
    exact ⟨y,fun z e => by rw [← (two_rows hp).mp ⟨pl,pr⟩ y x z e];exact hy⟩
  · rintro ⟨c,comm,cap⟩
    let k : Y → X → ℝ := fun y x => if c x=y then 1 else 0
    have h : SafeRow l p k ∧ SafeRow r p k := by
      apply (two_rows hp).mpr
      intro y x z e
      simp only [k,comm x z e]
    refine ⟨k,fun y x => by unfold k;split <;> simp,fun x => by simp [k],h.1,h.2,?_⟩
    intro y
    let f : Cell k y → {x // c x=y} := fun x => ⟨x.val,by
      have a := x.property
      by_contra w
      simp [k,w] at a⟩
    have inj : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun u : {x // c x=y} => u.val) e)
    exact (Fintype.card_le_of_injective f inj).trans (cap y)

end
end Relations
