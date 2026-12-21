import View

/-! The future family of queries is decided after the write. An exact answer
to each query is equivalent to preserving the joint word of their values.
The writer and decoder know the public symbol. -/
namespace Relations
noncomputable section
open Finset
open scoped Classical

variable {X Y I A : Type} [Fintype X] {b : ℕ}

abbrev Cell (q : Y → X → ℝ) (y : Y) := {x : X // 0 < q y x}

def Slots (q : Y → X → ℝ) (b : ℕ) :=
  ∀ y, Fintype.card (Cell q y) ≤ b

def Later (ask : X → I → A) (q : Y → X → ℝ) (b : ℕ) :=
  ∃ (write : ∀ y, Cell q y → Fin b) (read : Y → Fin b → I → A),
    ∀ y (x : Cell q y) i, read y (write y x) i = ask x.val i

theorem later_iff (ask : X → I → A) (sep : Function.Injective ask)
    {q : Y → X → ℝ} (occurs : ∀ y, ∃ x, 0 < q y x) :
    Later ask q b ↔ Slots q b := by
  constructor
  · rintro ⟨write,read,h⟩ y
    have inj : Function.Injective (write y) := by
      intro x z hx
      apply Subtype.ext
      apply sep
      funext i
      rw [← h y x,← h y z,hx]
    simpa using Fintype.card_le_of_injective _ inj
  · intro hs
    have pack (y : Y) : Nonempty (Cell q y ↪ Fin b) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hs y)
    let w (y : Y) := Classical.choice (pack y)
    have (y : Y) : Nonempty (Cell q y) := nonempty_subtype.mpr (occurs y)
    refine ⟨fun y => w y,fun y s => ask (Function.invFun (w y) s).val,fun y z i => ?_⟩
    dsimp only
    rw [Function.leftInverse_invFun (w y).injective z]

theorem slot_transfer {q v : Y → X → ℝ} (same : ∀ y x, 0 < q y x ↔ 0 < v y x) :
    Slots q b ↔ Slots v b := by
  have e (y : Y) : Cell q y ≃ Cell v y :=
    { toFun := fun x => ⟨x.val,(same y _).mp x.property⟩
      invFun := fun x => ⟨x.val,(same y _).mpr x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact forall_congr' fun y => by rw [Fintype.card_congr (e y)]

def Neutral (d : I → X → ℝ) (q : Y → X → ℝ) :=
  ∀ y i, ∑ x, q y x * d i x = 0

def Reads (now : X → A) (q : Y → X → ℝ) :=
  ∃ decode : Y → A, ∀ y x, 0<q y x → decode y = now x

theorem occurs_of_sum {q : Y → X → ℝ} (hy : ∀ y, 0 < ∑ x, q y x) (y : Y) :
    ∃ x, 0 < q y x := by
  by_contra! e
  exact (hy y).not_ge (sum_nonpos fun x _ => e x)

theorem neutral_fixes {q : Y → X → ℝ} {g : X → ℝ} {d : Y → ℝ}
    (fixes : ∀ y x, 0 < q y x → g x = d y)
    (nn : ∀ y x, 0 ≤ q y x) (pos : ∀ y, 0 < ∑ x, q y x)
    (ok : ∀ y, ∑ x, q y x * g x = 0) : ∀ y, d y=0 := by
  intro y
  have h : (∑ x, q y x) * d y = 0 := by
    rw [sum_mul,← ok y]
    apply sum_congr rfl
    intro x _
    rcases (nn y x).eq_or_lt with e|e
    · rw [← e,zero_mul,zero_mul]
    · rw [fixes y x e]
  exact (mul_eq_zero.mp h).resolve_left (pos y).ne'

end
end Relations
