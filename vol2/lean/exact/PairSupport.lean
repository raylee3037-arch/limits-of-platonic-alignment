import Worlds

/-! Only the positive pairs of the actual views matter for exact existence.
A star of support tables about any one observed view already suffices. -/
namespace Align
noncomputable section
open Function
variable {S T M : Type} {V : M → Type} {v : ∀ i, S → V i} {w : ∀ i, T → V i}

def PairSupport (v : ∀ i, S → V i) (b i : M) (a : V b) (x : V i) : Prop :=
  ∃ s, v b s = a ∧ v i s = x

theorem transport_label (b : M)
    (H : ∀ i a x, PairSupport v b i a x → PairSupport w b i a x) :
    ∃ f : Quotient (partition v) → Quotient (partition w),
      ∀ s t, v b s = w b t → f (label v s) = label w t := by
  have pair (i : M) (s : S) : ∃ t, w b t = v b s ∧ w i t = v i s :=
    H i _ _ ⟨s,rfl,rfl⟩
  choose u hu using pair
  have base {s : S} {t : T} (h : v b s = w b t) : label w (u b s) = label w t :=
    (label_eq w).mpr (.rel _ _ ⟨b,(hu b s).1.trans h⟩)
  have respects : FactorsThrough (label w ∘ u b) (label v) := by
    apply (common_label v _).mp
    intro i s s' e
    have mid : label w (u i s) = label w (u i s') :=
      (label_eq w).mpr (.rel _ _ ⟨i,(hu i s).2.trans (e.trans (hu i s').2.symm)⟩)
    exact (base (hu i s).1.symm).trans (mid.trans (base (hu i s').1.symm).symm)
  refine ⟨Quotient.lift (label w ∘ u b) ?_, fun s t e => base e⟩
  exact fun _ _ e => respects (Quotient.sound e)

theorem star_partition (b : M)
    (H : ∀ i a x, PairSupport v b i a x ↔ PairSupport w b i a x) :
    Nonempty (Quotient (partition v) ≃ Quotient (partition w)) := by
  obtain ⟨f,hf⟩ := transport_label b (v := v) (w := w) fun i a x => (H i a x).mp
  obtain ⟨g,hg⟩ := transport_label b (v := w) (w := v) fun i a x => (H i a x).mpr
  refine ⟨⟨f,g,?_,?_⟩⟩
  · intro c
    obtain ⟨s,rfl⟩ := Quotient.mk_surjective c
    obtain ⟨t,ht,_⟩ := (H b (v b s) (v b s)).mp ⟨s,rfl,rfl⟩
    change g (f (label v s)) = label v s
    rw [hf s t ht.symm, hg t s ht]
  · intro c
    obtain ⟨t,rfl⟩ := Quotient.mk_surjective c
    obtain ⟨s,hs,_⟩ := (H b (w b t) (w b t)).mpr ⟨t,rfl,rfl⟩
    change f (g (label w t)) = label w t
    rw [hg t s hs.symm, hf s t hs]

/-- Identical *actual* pair supports force identical feasibility, even for many views. -/
theorem star_suffices [Fintype S] [Fintype T] [Nonempty S] [Nonempty T]
    {p : S → ℝ} {q : T → ℝ} (hp : ∀ s, 0 < p s) (hq : ∀ t, 0 < q t)
    (b : M) (H : ∀ i a x, PairSupport v b i a x ↔ PairSupport w b i a x) (m : ℕ) :
    Joint p v m ↔ Joint q w m := by
  obtain ⟨e⟩ := star_partition b H
  rw [joint_iff hp, joint_iff hq, Nat.card_congr e]

end
end Align
