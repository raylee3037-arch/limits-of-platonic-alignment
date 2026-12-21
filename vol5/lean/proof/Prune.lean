import Conditional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Descending linear constraints for exact prediction. Coordinates
are normalized by the target law. Equal-action contexts are compared
only when they are both supported by the forecast experiment. -/
namespace Platonic
noncomputable section
open Align Approx Function Finset Module
open scoped InnerProductSpace Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Type} {m : ℕ}

structure Tests (J E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  read : J → E →ₗ[ℝ] ℝ
  next : J → E →ₗ[ℝ] ℝ

def Consistent (t : Tests J E) (f : Fin m → E) :=
  ∀ j, (∀ a, t.read j (f a) = 0) → ∀ a, t.next j (f a) = 0

def Includes (V : Submodule ℝ E) (f : Fin m → E) := ∀ a, f a ∈ V

def dead (t : Tests J E) (V : Submodule ℝ E) (j : J) :=
  ∀ v ∈ V, t.read j v = 0

def prune (t : Tests J E) (V : Submodule ℝ E) : Submodule ℝ E where
  carrier := {v | v ∈ V ∧ ∀ j, dead t V j → t.next j v = 0}
  add_mem' := by
    rintro x y ⟨hx,a⟩ ⟨hy,b⟩
    exact ⟨V.add_mem hx hy,fun j hj => by rw [map_add,a j hj,b j hj,add_zero]⟩
  zero_mem' := ⟨V.zero_mem,fun j _ => map_zero _⟩
  smul_mem' := by
    rintro a v ⟨hv,h⟩
    exact ⟨V.smul_mem a hv,fun j hj => by rw [map_smul,h j hj,smul_zero]⟩

def descend (t : Tests J E) (V : Submodule ℝ E) : ℕ → Submodule ℝ E
  | 0 => V
  | n+1 => prune t (descend t V n)

theorem prune_le (t : Tests J E) (V : Submodule ℝ E) : prune t V ≤ V := fun _ h => h.1

theorem prune_mono (t : Tests J E) {V W : Submodule ℝ E} (h : V ≤ W) :
    prune t V ≤ prune t W := by
  intro v a
  exact ⟨h a.1,fun j hj => a.2 j fun x hx => hj _ (h hx)⟩

theorem descend_le (t : Tests J E) (V : Submodule ℝ E) (n : ℕ) : descend t V n ≤ V := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (prune_le _ _).trans ih

theorem never_cut {t : Tests J E} {V : Submodule ℝ E} {f : Fin m → E}
    (a : Consistent t f) (b : Includes V f) (n : ℕ) : Includes (descend t V n) f := by
  induction n with
  | zero => exact b
  | succ n ih =>
    exact fun i => ⟨ih i,fun j h => a j (fun k => h _ (ih k)) i⟩

theorem max_fixed {t : Tests J E} {V W : Submodule ℝ E} (a : prune t W = W)
    (b : W ≤ V) (n : ℕ) : W ≤ descend t V n := by
  induction n with
  | zero => exact b
  | succ n ih => exact a.ge.trans (prune_mono t ih)

theorem distinguishes_suffices {t : Tests J E} {V : Submodule ℝ E}
    (stable : prune t V = V) {f : Fin m → E} (h : Includes V f)
    (sep : ∀ j, (∀ a, t.read j (f a) = 0) → dead t V j) :
    Consistent t f := by
  intro j eq a
  have he : f a ∈ prune t V := stable.symm ▸ h a
  exact he.2 j (sep j eq)

variable [FiniteDimensional ℝ E]

theorem prune_stops (t : Tests J E) (V : Submodule ℝ E) (n : ℕ) :
    prune t (descend t V n) = descend t V n ∨
    finrank ℝ (descend t V n) + n < finrank ℝ V + 1 := by
  induction n with
  | zero => right;exact Nat.lt_succ_self (finrank ℝ V)
  | succ n ih =>
    rw [descend]
    by_cases h : prune t (descend t V n) = descend t V n
    · left;rw [h,h]
    right
    have a := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (prune_le _ _) h)
    have e := ih.resolve_left h
    omega

/-- At the starting dimension the sequence has stabilized, also if all
the optional coordinates have been removed. -/
theorem stable_at_rank (t : Tests J E) (V : Submodule ℝ E) :
    prune t (descend t V (finrank ℝ V)) = descend t V (finrank ℝ V) := by
  let W := descend t V (finrank ℝ V)
  by_contra h
  have a := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (prune_le _ _) h)
  have b := (prune_stops t V (finrank ℝ V)).resolve_left h
  omega

section concrete
variable {X U A : Type} [Fintype X] [Fintype U]
def contexts (d : Forecast U X A) := {q : U × U // d.action q.1 = d.action q.2}

def valueAt (p : X → ℝ) (x : X) : Space X →ₗ[ℝ] ℝ where
  toFun v := v x / √(p x)
  map_add' a b := add_div _ _ _
  map_smul' a v := by simp [mul_div_assoc]

def expectAt (d : Forecast U X A) (p : X → ℝ) (u : U) : Space X →ₗ[ℝ] ℝ :=
  ∑ y, d.k u y • valueAt p y

def forecastTests (d : Forecast U X A) (p : X → ℝ) : Tests (contexts d) (Space X) where
  read q := valueAt p (d.x q.val.1) - valueAt p (d.x q.val.2)
  next q := expectAt d p q.val.1 - expectAt d p q.val.2

theorem expected_component (d : Forecast U X A) {p : X → ℝ} (hp : ∀ x, 0 < p x)
    (u : U) (f : X → Vec m) (j : Fin m) :
    expectAt d p u (cols p f j) = means d f u j := by
  simp only [expectAt,LinearMap.sum_apply,LinearMap.smul_apply,means,mean,
    WithLp.ofLp_sum,Finset.sum_apply]
  exact sum_congr rfl fun y _ => congrArg (fun v => d.k u y * v) (read_col hp f j y)

theorem consistency_iff (d : Forecast U X A) {p : X → ℝ} (hp : ∀ x, 0 < p x)
    (f : X → Vec m) : Compatible d f ↔ Consistent (forecastTests d p) (cols p f) := by
  have r (q : contexts d) (j : Fin m) :
      (forecastTests d p).read q (cols p f j) =
        f (d.x q.val.1) j - f (d.x q.val.2) j :=
    congrArg₂ (· - ·) (read_col hp f j _) (read_col hp f j _)
  have s (q : contexts d) (j : Fin m) :
      (forecastTests d p).next q (cols p f j) =
        means d f q.val.1 j - means d f q.val.2 j :=
    congrArg₂ (· - ·) (expected_component d hp _ f j) (expected_component d hp _ f j)
  constructor
  · intro h q e j
    have eq : token d f q.val.1 = token d f q.val.2 := by
      refine Prod.ext ?_ q.property
      change f (d.x _) = f (d.x _)
      ext i
      exact sub_eq_zero.mp ((r q i).symm.trans (e i))
    rw [s,h eq,sub_self]
  intro h u v e
  have eq : f (d.x u) = f (d.x v) := congrArg Prod.fst e
  let q : contexts d := ⟨(u,v),congrArg Prod.snd e⟩
  have a : ∀ i, (forecastTests d p).read q (cols p f i) = 0 := by
    intro i
    rw [r]
    change f (d.x u) i - f (d.x v) i = 0
    rw [eq,sub_self]
  ext j
  exact sub_eq_zero.mp ((s q j).symm.trans (h q a j))
end concrete

end
end Platonic
