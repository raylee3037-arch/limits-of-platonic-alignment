import PositivePairs

/-! A task on the world pushes forward to each actual observation alphabet.
An isolated leading local eigenspace determines all local white minimizers.
Its pullback gives an exact test against *any* proposed world target. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
variable {S X : Type} [Fintype S] {p : S → ℝ} {π : S → S → ℝ}
  {x : S → X} {m : ℕ}

def pushed (π : S → S → ℝ) (x : S → X) (a b : X) : ℝ :=
  mass (fun s => mass (π s) x b) x a

theorem pushed_pairs [Fintype X] (hπ : PositivePairs p π) (x : S → X) :
    PositivePairs (mass p x) (pushed π x) := by
  classical
  constructor
  · intro a b
    unfold pushed mass
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => hπ.nn i j
  · intro a b
    unfold pushed mass
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => hπ.sym t s
  · intro a
    unfold pushed
    change (∑ b, ∑ s with x s = a, mass (π s) x b) = _
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    simpa only [mul_one,hπ.marginal] using push_sum (π s) x (fun _ => 1)

theorem pushed_cost [Fintype X] (π : S → S → ℝ) (x : S → X) (f : X → Vec m) :
    positiveCost (pushed π x) f = positiveCost π (f ∘ x) := by
  unfold positiveCost pushed
  rw [sum_comm]
  simp only [push_sum (fun s => mass (π s) x _) x (fun a => ‖f a - f _‖^2)]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => push_sum (π s) x (fun b => ‖f (x s) - f b‖^2)

def Minimizes (p : S → ℝ) (π : S → S → ℝ) (x : S → X) (f : X → Vec m) : Prop :=
  White p (f ∘ x) ∧ ∀ g : X → Vec m, White p (g ∘ x) →
    positiveCost π (f ∘ x) ≤ positiveCost π (g ∘ x)


/-- Tight visibility bounds relative to a designated world band. All errors
are totals over the m coordinates. The last inequality controls every local
population minimizer, with no gap assumption on the local objective. -/
theorem population_window {n : ℕ} {B : Band (Space S) n m}
    (hp : ∀ s, 0 < p s) (hπ : PositivePairs p π) (ha : acts p π B)
    {h : S → Vec m} (hh : White p h) (he : ideal B = cols p h)
    {f : X → Vec m} (hf : Minimizes p π x f) :
    let d := (m:ℝ) - visible (view p x) (ideal B)
    let r := positiveCost π (f ∘ x) - positiveCost π h
    2 * (B.inside-B.outside) * d ≤ r ∧
    r ≤ 2 * (B.top-B.bottom) * d ∧
    (B.inside-B.outside) * fixedFloor p h (f ∘ x) ≤ 2 * (B.top-B.bottom) * d := by
  dsimp only
  obtain ⟨u,hu,eu⟩ := decode hp x hf.1
  have lo := restricted_lower B (view p x) hu
  rw [← funext eu,← positive_excess hp hπ ha hh he hf.1] at lo
  obtain ⟨v,hv,hv'⟩ := restricted_upper B (view p x)
    ((local_dimension hp x).mp ⟨f,hf.1⟩)
  obtain ⟨g,hg,eg⟩ := encode hp x hv
  rw [← funext eg,← positive_excess hp hπ ha hh he hg] at hv'
  have hi := (sub_le_sub_right (hf.2 g hg) (positiveCost π h)).trans hv'
  have e := task_rotation hp hh hf.1 he
  rw [← positive_excess hp hπ ha hh he hf.1] at e
  exact ⟨lo,hi,e.trans hi⟩

/-- For each view the data include an ordered eigendecomposition of its
own normalized positive-pair law, with a strict gap at dimension m. -/
structure Compressed [Fintype X] (p : S → ℝ) (π : S → S → ℝ)
    (x : S → X) (m : ℕ) where
  onto : Function.Surjective x
  frame : X → Vec m
  white : White (mass p x) frame
  n : ℕ
  band : Band (Space X) n m
  action : acts (mass p x) (pushed π x) band
  selected : ideal band = cols (mass p x) frame
  gap : band.outside < band.inside

theorem positive_rotate (π : S → S → ℝ) (f : S → Vec m) (Q : Rotation m) :
    positiveCost π (Q ∘ f) = positiveCost π f := by
  simp only [positiveCost,Function.comp_apply,← map_sub,Q.norm_map]

theorem fixed_nonneg (hp : ∀ s, 0 < p s) (h g : S → Vec m) :
    0 ≤ fixedFloor p h g := by
  obtain ⟨Q,e⟩ := fixed_attain hp h g
  rw [← e]
  exact sum_nonneg fun s _ => mul_nonneg (hp s).le (sq_nonneg _)

theorem Compressed.deficit [Fintype X] (C : Compressed p π x m)
    (hp : ∀ s, 0 < p s) (hπ : PositivePairs p π)
    {f : X → Vec m} (hf : White p (f ∘ x)) :
    (C.band.inside-C.band.outside) * fixedFloor (mass p x) C.frame f ≤
      positiveCost π (f ∘ x) - positiveCost π (C.frame ∘ x) := by
  have hx := mass_pos hp C.onto
  have h := (white_comp p x f).mp hf
  rw [← pushed_cost,← pushed_cost,positive_excess hx (pushed_pairs hπ x)
    C.action C.white C.selected h]
  exact task_rotation hx C.white h C.selected

theorem Compressed.attains [Fintype X] (C : Compressed p π x m)
    (hp : ∀ s, 0 < p s) (hπ : PositivePairs p π) :
    Minimizes p π x C.frame := by
  refine ⟨(white_comp p x _).mpr C.white,fun g hg => ?_⟩
  exact sub_nonneg.mp (le_trans (mul_nonneg (sub_nonneg.mpr C.gap.le)
    (fixed_nonneg (mass_pos hp C.onto) _ _)) (C.deficit hp hπ hg))

theorem Compressed.optimum_iff [Fintype X] (C : Compressed p π x m)
    (hp : ∀ s, 0 < p s) (hπ : PositivePairs p π) (f : X → Vec m) :
    Minimizes p π x f ↔ ∃ Q : Rotation m, C.frame = Q ∘ f := by
  have e := C.attains hp hπ
  constructor
  · intro hf
    have h := (C.deficit hp hπ hf.1).trans (sub_nonpos.mpr (hf.2 _ e.1))
    have hx := mass_pos hp C.onto
    have le : fixedFloor (mass p x) C.frame f ≤ 0 := by
      by_contra! h'
      exact (mul_pos (sub_pos.mpr C.gap) h').not_ge h
    obtain ⟨Q,hQ⟩ := (fixed_iff hx _ _ _).mpr le
    exact ⟨Q,funext ((err_zero_iff hx).mp hQ)⟩
  · rintro ⟨Q,hQ⟩
    have e' : C.frame ∘ x = Q ∘ (f ∘ x) := by rw [hQ]; rfl
    rw [Minimizes,e',positive_rotate] at e
    have hf := white_rotate e.1 Q.symm
    exact ⟨by simpa [Function.comp_def] using hf,e.2⟩

theorem Compressed.target_test [Fintype X] (C : Compressed p π x m)
    (hp : ∀ s, 0 < p s) (hπ : PositivePairs p π)
    {f : X → Vec m} (hf : Minimizes p π x f) (h : S → Vec m) (b : ℝ) :
    (∃ Q : Rotation m, err p h (Q ∘ (f ∘ x)) ≤ b) ↔
      fixedFloor p h (C.frame ∘ x) ≤ b := by
  obtain ⟨R,hR⟩ := (C.optimum_iff hp hπ f).mp hf
  rw [← fixed_iff hp,hR]
  constructor
  · rintro ⟨Q,hQ⟩
    refine ⟨R.symm.trans Q,?_⟩
    simpa [Function.comp_def] using hQ
  · rintro ⟨Q,hQ⟩
    exact ⟨R.trans Q,hQ⟩

/-- No choice of the local minimizers affects this simultaneous test.
The world target can be constrained by any predicate, including whiteness. -/
theorem optima_star_iff {I : Type} {V : I → Type} [∀ i, Fintype (V i)]
    {v : ∀ i, S → V i} (C : ∀ i, Compressed p π (v i) m)
    (hp : ∀ s, 0 < p s) (hπ : PositivePairs p π)
    {f : ∀ i, V i → Vec m} (hf : ∀ i, Minimizes p π (v i) (f i))
    (A : (S → Vec m) → Prop) (b : I → ℝ) :
    (∃ h, A h ∧ ∀ i, ∃ Q : Rotation m, err p h (Q ∘ (f i ∘ v i)) ≤ b i) ↔
      ∃ h, A h ∧ ∀ i, fixedFloor p h ((C i).frame ∘ v i) ≤ b i :=
  exists_congr fun h => and_congr_right fun _ => forall_congr' fun i =>
    (C i).target_test hp hπ (hf i) h (b i)

end
end Approx
