import Whitening

/-! All states in S have positive mass. Each view is an arbitrary map on S.
No model class, objective, or parameterization of the encoders is assumed. -/
namespace Align
noncomputable section
open Function Relation

variable {S X Y C M : Type} {V : M → Type} {m : ℕ}

/-- Realize one *prescribed* target through each view, up to its own single
orthogonal map. This says nothing about how the encoders would be learned. -/
def Realizes (v : ∀ i, S → V i) (h : S → Vec m) : Prop :=
  ∀ i, ∃ (f : V i → Vec m) (Q : Rotation m), ∀ s, h s = Q (f (v i s))

theorem target_iff (v : ∀ i, S → V i) (h : S → Vec m) :
    Realizes v h ↔ ∀ i, FactorsThrough h (v i) := by
  constructor
  · intro H i
    obtain ⟨f,Q,e⟩ := H i
    intro s t he
    rw [e,e,he]
  · intro H i
    exact ⟨extend (v i) h (fun _ => 0), LinearIsometryEquiv.refl ℝ _,
      fun s => ((H i).extend_apply (fun _ => 0) s).symm⟩

theorem faithful_iff (v : ∀ i, S → V i) {h : S → Vec m} (hh : Injective h) :
    Realizes v h ↔ ∀ i, Injective (v i) := by
  rw [target_iff]
  exact ⟨fun H i _ _ e => hh (H i e), fun H i => (H i).factorsThrough h⟩

def linked (v : ∀ i, S → V i) (s t : S) : Prop := ∃ i, v i s = v i t

def partition (v : ∀ i, S → V i) : Setoid S :=
  ⟨EqvGen (linked v), EqvGen.is_equivalence _⟩

def label (v : ∀ i, S → V i) : S → Quotient (partition v) := Quotient.mk _

theorem label_eq (v : ∀ i, S → V i) {s t : S} :
    label v s = label v t ↔ EqvGen (linked v) s t :=
  ⟨Quotient.exact,fun h => Quotient.sound (s := partition v) h⟩

theorem common_label (v : ∀ i, S → V i) (h : S → C) :
    (∀ i, FactorsThrough h (v i)) ↔ FactorsThrough h (label v) := by
  constructor
  · intro H s t he
    have e := (label_eq v).mp he
    clear he
    induction e with
    | rel s t e => obtain ⟨i,hi⟩ := e; exact H i hi
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro H i s t e
    exact H ((label_eq v).mpr (.rel _ _ ⟨i,e⟩))

variable [Fintype S]

def Joint (p : S → ℝ) (v : ∀ i, S → V i) (m : ℕ) : Prop :=
  ∃ h : S → Vec m, White p h ∧ Realizes v h

theorem through_count [Nonempty S] [Fintype C] {p : S → ℝ} (hp : ∀ s, 0 < p s)
    {c : S → C} (hc : Surjective c) (m : ℕ) :
    (∃ h : S → Vec m, White p h ∧ FactorsThrough h c) ↔ m + 1 ≤ Fintype.card C := by
  have : Nonempty C := Nonempty.map c ‹Nonempty S›
  rw [← white_iff (mass_pos hp hc)]
  constructor
  · rintro ⟨h,hw,hh⟩
    obtain ⟨u,rfl⟩ := (factorsThrough_iff _).mp hh
    exact ⟨u,(white_comp p c u).mp hw⟩
  · rintro ⟨u,hu⟩
    exact ⟨u ∘ c,(white_comp p c u).mpr hu,fun _ _ e => congrArg u e⟩

/-- Exact existence criterion for any family of views, with arbitrary codomains. -/
theorem joint_iff [Nonempty S] {p : S → ℝ} (hp : ∀ s, 0 < p s)
    (v : ∀ i, S → V i) (m : ℕ) :
    Joint p v m ↔ m + 1 ≤ Nat.card (Quotient (partition v)) := by
  classical
  let := Fintype.ofFinite (Quotient (partition v))
  rw [Nat.card_eq_fintype_card]
  simp only [Joint,target_iff,common_label]
  exact through_count hp (c := label v) Quotient.mk_surjective m

/-- The original two-encoder question. Both representations are whitened. -/
def Possible (p : S → ℝ) (x : S → X) (y : S → Y) (m : ℕ) : Prop :=
  ∃ (f : X → Vec m) (g : Y → Vec m) (Q : Rotation m),
    White p (f ∘ x) ∧ White p (g ∘ y) ∧ ∀ s, f (x s) = Q (g (y s))

theorem possible_iff (p : S → ℝ) (x : S → X) (y : S → Y) (m : ℕ) :
    Possible p x y m ↔
      ∃ h : S → Vec m, White p h ∧ FactorsThrough h x ∧ FactorsThrough h y := by
  constructor
  · rintro ⟨f,g,Q,hf,_,e⟩
    refine ⟨f ∘ x,hf,fun _ _ he => congrArg f he,?_⟩
    intro s t he
    simp only [comp_apply,e,he]
  · rintro ⟨h,hw,hx,hy⟩
    obtain ⟨f,ef⟩ := (factorsThrough_iff _).mp hx
    obtain ⟨g,eg⟩ := (factorsThrough_iff _).mp hy
    exact ⟨f,g,LinearIsometryEquiv.refl ℝ _,ef ▸ hw,eg ▸ hw,congrFun (ef.symm.trans eg)⟩

/-- A certificate for evaluating the component count without enumerating a quotient.
Inside each label every left value can occur with every right value. -/
structure Blocks (x : S → X) (y : S → Y) (c : S → C) : Prop where
  onto : Surjective c
  left : FactorsThrough c x
  right : FactorsThrough c y
  fill : ∀ s t, c s = c t → ∃ u, x u = x s ∧ y u = y t

theorem block_count [Nonempty S] [Fintype C] {p : S → ℝ} (hp : ∀ s, 0 < p s)
    {c : S → C} {x : S → X} {y : S → Y} (hc : Blocks x y c) (m : ℕ) :
    Possible p x y m ↔ m + 1 ≤ Fintype.card C := by
  rw [possible_iff, ← through_count hp hc.onto]
  apply exists_congr
  intro h
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨hx,hy⟩ s t e
    obtain ⟨u,hu,hv⟩ := hc.fill s t e
    exact (hx hu).symm.trans (hy hv)
  · exact fun H => ⟨fun _ _ e => H (hc.left e), fun _ _ e => H (hc.right e)⟩

end
end Align
