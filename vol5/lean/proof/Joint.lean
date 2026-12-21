import Orbits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Joint error budgets expressed with one rank-limited Gram factor.
No assumption of pooled or native whitening in this section. -/
namespace Platonic
noncomputable section
open Align Finset
open scoped InnerProductSpace Classical
variable {I S G : Type} {m : ℕ}

def FactorGram {T : Type} (m : ℕ) (K : T → T → ℝ) :=
  ∃ z : T → Vec m, gram z = K

def SameBlocks (K : I → S → S → ℝ) (W : I × S → I × S → ℝ) :=
  ∀ i s t, W (i,s) (i,t) = K i s t

def gapAt (W : I × S → I × S → ℝ) (i j : I) (s : S) :=
  W (i,s) (i,s) + W (j,s) (j,s) - 2 * W (i,s) (j,s)

variable [Fintype S]

def Fits (w : G → S → ℝ) (b : I → I → G → ℝ) (f : I → S → Vec m) :=
  ∃ Q : I → Rotation m, ∀ i j g,
    ∑ s, w g s * ‖Q i (f i s) - Q j (f j s)‖^2 ≤ b i j g

def BlockFits (m : ℕ) (w : G → S → ℝ) (b : I → I → G → ℝ) (K : I → S → S → ℝ) :=
  ∃ W : I × S → I × S → ℝ, FactorGram m W ∧ SameBlocks K W ∧
    ∀ i j g, ∑ s, w g s * gapAt W i j s ≤ b i j g

omit [Fintype S] in
theorem gap_eq (z : I × S → Vec m) (i j : I) (s : S) :
    gapAt (gram z) i j s = ‖z (i,s) - z (j,s)‖^2 := by
  rw [gapAt, norm_sub_sq_real]
  simp only [gram,real_inner_self_eq_norm_sq]
  ring

theorem fixed_block_iff (w : G → S → ℝ) (b : I → I → G → ℝ) (f : I → S → Vec m) :
    Fits w b f ↔ BlockFits m w b (fun i => gram (f i)) := by
  constructor
  · rintro ⟨Q,h⟩
    let z : I × S → Vec m := fun p => Q p.1 (f p.1 p.2)
    refine ⟨gram z,⟨z,rfl⟩,?_,?_⟩
    · intro i s t
      exact (Q i).inner_map_map _ _
    intro i j g
    simp only [gap_eq]
    exact h i j g
  rintro ⟨W,⟨z,rfl⟩,hw,he⟩
  have t : ∀ i, Rotates (fun s => z (i,s)) (f i) := fun i =>
    gram_rotation (funext fun s => funext fun u => hw i s u)
  unfold Rotates at t
  choose Q hQ using t
  refine ⟨Q,fun i j g => ?_⟩
  simpa only [gap_eq,hQ] using he i j g

def ImageK (V : I → Set (S → Vec m)) (i : I) := gram '' V i

theorem all_block_iff (V : I → Set (S → Vec m))
    (w : G → S → ℝ) (b : I → I → G → ℝ) :
    (∀ f : I → S → Vec m, (∀ i, f i ∈ V i) → Fits w b f) ↔
    ∀ K, (∀ i, K i ∈ ImageK V i) → BlockFits m w b K := by
  constructor
  · intro h K z
    have zz : ∀ i, ∃ f ∈ V i, gram f = K i := z
    choose f hf he using zz
    have e : (fun i => gram (f i)) = K := funext he
    rw [← e]
    exact (fixed_block_iff _ _ _).mp (h f hf)
  intro h f hf
  exact (fixed_block_iff _ _ _).mpr (h _ fun i => ⟨f i,hf i,rfl⟩)

/-- The time/environment weights need not exhaust the event law.
The same rotation is selected outside the group quantifier. -/
theorem anchor_iff (V : I → Set (S → Vec m)) (w : G → S → ℝ)
    (b : I → G → ℝ) (h : S → Vec m) :
    (∀ i, ∀ f ∈ V i, ∃ Q : Rotation m, ∀ g,
      ∑ s, w g s * ‖h s-Q (f s)‖^2 ≤ b i g) ↔
    ∀ i, ∀ K ∈ ImageK V i, ∃ x : S → Vec m, gram x = K ∧
      ∀ g, ∑ s, w g s * ‖h s-x s‖^2 ≤ b i g := by
  constructor
  · rintro e i _ ⟨f,hf,rfl⟩
    obtain ⟨Q,hQ⟩ := e i f hf
    exact ⟨Q ∘ f,rotated_gram ⟨Q,fun _ => rfl⟩,hQ⟩
  intro e i f hf
  obtain ⟨x,hx,he⟩ := e i _ ⟨f,hf,rfl⟩
  obtain ⟨Q,hQ⟩ := gram_rotation hx
  exact ⟨Q,by simpa only [hQ] using he⟩

/- The scalar three-node obstruction at the boundary 2. The three
freely chosen relative signs cannot all be negative. -/
omit [Fintype S] in
theorem sign_triangle {a b c : ℝ} (ha : a^2=1) (hb : b^2=1) (hc : c^2=1) :
    0 < a*b ∨ 0 < b*c ∨ 0 < c*a := by
  by_contra! h
  have eq : (a*b)*(b*c)*(c*a) = 1 := by
    calc
      _ = a^2*b^2*c^2 := by ring
      _ = _ := by rw [ha,hb,hc];norm_num
  linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos h.1 h.2.1) h.2.2]

end
end Platonic
