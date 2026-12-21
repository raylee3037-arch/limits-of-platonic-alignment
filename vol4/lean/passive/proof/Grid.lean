import Uniform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace PhysicalID
noncomputable section
open Finset Real
open scoped Classical

variable {T W J B : Type} [Fintype T] [Fintype W] [Fintype J] [Fintype B]

/-- Finitely many worlds. Only separation across opposite answers is needed. -/
theorem finite_worlds_iff (P : W → T → ℝ) (hp : ∀ w, Law (P w)) (yes : W → Prop) :
    (∀ a : ℝ, 0 < a → ∃ n, CanTest P yes n a) ↔ ∀ u v, yes u → ¬yes v → P u ≠ P v := by
  rw [uniform_iff P hp yes]
  constructor
  · rintro ⟨d,hd,h⟩ u v hu hv eq
    obtain ⟨i,hi⟩ := h u v hu hv
    rw [eq,sub_self,abs_zero] at hi
    linarith
  · intro h
    let g := fun x : W × W × T => |P x.1 x.2.2 - P x.2.1 x.2.2|
    let s := (insert 1 (univ.image g)).filter fun a => 0 < a
    have h1 : (1:ℝ) ∈ s := by simp [s]
    have ne : s.Nonempty := ⟨1,h1⟩
    have pos := (mem_filter.mp (min'_mem s ne)).2
    refine ⟨s.min' ne / 2,by positivity,?_⟩
    intro u v hu hv
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (h u v hu hv)
    have mem : g (u,v,i) ∈ s := by
      apply mem_filter.mpr
      exact ⟨mem_insert_of_mem (mem_image_of_mem g (mem_univ _)),abs_pos.mpr (sub_ne_zero.mpr hi)⟩
    refine ⟨i,?_⟩
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact min'_le s _ mem

/-- The first Boolean in the world indicates equal signs across environments.
A record is an environment, a bin (possibly including grid offset), and a bit. -/
def pairedLaw (base : ℝ) (f : J → B → ℝ) (w : Bool × J) (t : Bool × B × Bool) : ℝ :=
  let d := if t.1 then (if w.1 then f w.2 t.2.1 else -f w.2 t.2.1) else f w.2 t.2.1
  if t.2.2 then base+d else base-d

theorem paired_test_iff (base : ℝ) (f : J → B → ℝ) (hp : ∀ w, Law (pairedLaw base f w)) :
    (∀ a : ℝ, 0 < a → ∃ n, CanTest (pairedLaw base f) (fun w => w.1=true) n a) ↔
      ∀ j, ∃ b, f j b ≠ 0 := by
  rw [finite_worlds_iff _ hp]
  constructor
  · intro h j
    by_contra! bad
    apply h (true,j) (false,j) rfl (by simp)
    funext t
    simp [pairedLaw,bad]
  · rintro h ⟨s,j⟩ ⟨z,k⟩ hs hz eq
    obtain ⟨b,hb⟩ := h j
    have h0 := congrFun eq (false,b,true)
    have h1 := congrFun eq (true,b,true)
    simp only at hs hz
    simp [pairedLaw,hs,hz] at h0 h1
    exact hb (by linarith)

variable {M : ℕ}

def increment (t d : ℝ) (b : Fin M) : ℝ :=
  sin (((b.val:ℝ)+1)*t+d) - sin ((b.val:ℝ)*t+d)

theorem multiple_zero {x : ℝ} (h : sin x = 0) (n : ℕ) : sin ((n:ℝ)*x) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,sin_add,h,ih]; ring

theorem grid_blind_iff (hm : 0 < M) (x : ℝ) :
    (∀ b : Fin M, increment x 0 b = 0) ↔ sin x = 0 := by
  constructor
  · intro h
    simpa [increment] using h ⟨0,hm⟩
  · intro h b
    rw [increment,add_zero,add_zero,← Nat.cast_succ,multiple_zero h,multiple_zero h,sub_zero]

theorem stagger_blind_iff (hm : 0 < M) (x : ℝ) :
    (∀ b : Bool × Fin M, increment (2*x) (if b.1 then x else 0) b.2 = 0) ↔ sin x = 0 := by
  constructor
  · intro h
    have h0 := (grid_blind_iff hm (2*x)).mp (fun b => h (false,b))
    have h1 := h (true,⟨0,hm⟩)
    simp [increment,sin_add,h0] at h1
    rcases sin_eq_zero_iff_cos_eq.mp h0 with hp|hn
    · rw [cos_two_mul] at hp
      nlinarith [sin_sq_add_cos_sq x,sq_nonneg (sin x)]
    · rw [hn] at h1
      linarith
  · intro h
    have h2 : sin (2*x)=0 := by rw [sin_two_mul,h];ring
    rintro ⟨s,b⟩
    rw [increment,← Nat.cast_succ,sin_add,sin_add,multiple_zero h2,multiple_zero h2]
    cases s <;> simp [h]

theorem grid_divides (hm : 0 < M) (j : ℕ) :
    sin ((j:ℝ)*π/M) = 0 ↔ (M:ℤ) ∣ (j:ℤ) := by
  rw [Real.sin_eq_zero_iff]
  have nz : (M:ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨n,hn⟩
    rw [eq_div_iff nz] at hn
    refine ⟨n,?_⟩
    have he : (j:ℝ) = (M:ℝ)*n := by
      apply mul_right_cancel₀ Real.pi_ne_zero
      rw [← hn]
      ring
    exact_mod_cast he
  · rintro ⟨n,hn⟩
    have he : (j:ℝ) = (M:ℝ)*n := by exact_mod_cast hn
    refine ⟨n,?_⟩
    rw [eq_div_iff nz,he]
    ring

theorem grid_identification (hm : 0 < M) (freq : J → ℕ) (base : ℝ)
    (scale : J → ℝ) (nz : ∀ j, scale j ≠ 0)
    (f : J → Fin M → ℝ)
    (formula : ∀ j b, f j b = scale j * increment (((2*freq j:ℕ):ℝ)*π/M) 0 b)
    (hp : ∀ w, Law (pairedLaw base f w)) :
    (∀ a : ℝ, 0 < a → ∃ n, CanTest (pairedLaw base f) (fun w => w.1=true) n a) ↔
      ∀ j, ¬ (M:ℤ) ∣ ((2*freq j:ℕ):ℤ) := by
  rw [paired_test_iff _ _ hp]
  apply forall_congr'
  intro j
  rw [← grid_divides hm,← grid_blind_iff hm,not_forall]
  simp [formula,nz]

theorem stagger_identification (hm : 0 < M) (freq : J → ℕ) (base : ℝ)
    (scale : J → ℝ) (nz : ∀ j, scale j ≠ 0)
    (f : J → Bool × Fin M → ℝ)
    (formula : ∀ j b, f j b = scale j * increment (2*((freq j:ℝ)*π/M))
      (if b.1 then (freq j:ℝ)*π/M else 0) b.2)
    (hp : ∀ w, Law (pairedLaw base f w)) :
    (∀ a : ℝ, 0 < a → ∃ n, CanTest (pairedLaw base f) (fun w => w.1=true) n a) ↔
      ∀ j, ¬ (M:ℤ) ∣ (freq j:ℤ) := by
  rw [paired_test_iff _ _ hp]
  apply forall_congr'
  intro j
  rw [← grid_divides hm,← stagger_blind_iff hm,not_forall]
  simp [formula,nz]

#print axioms finite_worlds_iff
#print axioms paired_test_iff
#print axioms multiple_zero
#print axioms grid_blind_iff
#print axioms stagger_blind_iff
#print axioms grid_divides
#print axioms grid_identification
#print axioms stagger_identification
end
end PhysicalID
