import PairSupport

/-! Two different questions about the world.
Even all observable statistics can be unchanged by adding an invisible bit.
On the other hand, a finite matched sample without repeats admits lookup tables. -/

namespace Align
noncomputable section
open Function Finset
variable {S M : Type} {V : M → Type} {m : ℕ}

/-- The same argument applies to population views and finite empirical views. -/
theorem injective_sample [Fintype S] [Nonempty S] {p : S → ℝ} (hp : ∀ s, 0 < p s)
    {v : ∀ i, S → V i} (hv : ∀ i, Injective (v i)) (m : ℕ) :
    Joint p v m ↔ m + 1 ≤ Fintype.card S := by
  rw [← white_iff hp]
  exact ⟨fun ⟨h,hw,_⟩ => ⟨h,hw⟩,fun ⟨h,hw⟩ =>
    ⟨h,hw,(target_iff v h).mpr (fun i => (hv i).factorsThrough h)⟩⟩

def hiddenViews (v : ∀ i, S → V i) (i : M) (t : S × Bool) := v i t.1

def hiddenLaw (p : S → ℝ) (t : S × Bool) := p t.1 / 2

theorem hidden_pos {p : S → ℝ} (hp : ∀ s, 0 < p s) (t : S × Bool) : 0 < hiddenLaw p t :=
  half_pos (hp t.1)

theorem hidden_one [Fintype S] {p : S → ℝ} (hp : ∑ s, p s = 1) : ∑ t, hiddenLaw p t = 1 := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,hiddenLaw,add_halves,hp]

/-- Agreement for every real statistic on the entire tuple of observed values. -/
theorem hidden_same [Fintype S] (p : S → ℝ) (v : ∀ i, S → V i) (u : (∀ i, V i) → ℝ) :
    (∑ t, hiddenLaw p t * u (fun i => hiddenViews v i t)) =
    ∑ s, p s * u (fun i => v i s) := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  rw [Fintype.sum_bool]
  unfold hiddenLaw hiddenViews
  dsimp
  ring

theorem hidden_no_faithful [Nonempty S] [Nonempty M] (v : ∀ i, S → V i)
    {h : S × Bool → Vec m} (hh : Injective h) : ¬ Realizes (hiddenViews v) h := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨i⟩ := ‹Nonempty M›
  intro r
  have e : (s,false) = (s,true) := ((faithful_iff _ hh).mp r i) rfl
  exact Bool.false_ne_true (congrArg Prod.snd e)

/-- Even the full observable law leaves world faithfulness underdetermined.
The statement compares all observables and uses the same target dimension. -/
theorem latent_ambiguity [Fintype S] [Nonempty S] [Nonempty M]
    (p : S → ℝ) (v : ∀ i, S → V i) (hv : ∀ i, Injective (v i))
    {h : S → Vec m} (hh : Injective h) :
    Realizes v h ∧
    (∀ u : (∀ i, V i) → ℝ, (∑ t, hiddenLaw p t * u (fun i => hiddenViews v i t)) =
      ∑ s, p s * u (fun i => v i s)) ∧
    (∀ g : S × Bool → Vec m, Injective g → ¬ Realizes (hiddenViews v) g) :=
  ⟨(faithful_iff v hh).mpr hv,hidden_same p v,fun _ hg => hidden_no_faithful v hg⟩

end
end Align
