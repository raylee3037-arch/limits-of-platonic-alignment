import ProbeLaw
import Mathlib.Algebra.Order.Floor.Div

/-! n settings, n+1 keys. A transcript of p yes/no questions is an
element of Fin (2^p). Every deterministic map to this type is allowed
since arbitrary membership questions on settings are available. -/
namespace Suspension
noncomputable section
open Finset
open scoped Classical
def groupSize {n p : ℕ} (c : Fin n → Fin (2^p)) (r : Fin (2^p)) :=
  (univ.filter fun x => c x=r).card
def maxLeaf (n p : ℕ) := n ⌈/⌉ (2^p)
def minPrivate (n p e : ℕ) := maxLeaf n p + ((n+1-maxLeaf n p) ⌈/⌉ e)
def SolvesLeaf (n k e b : ℕ) :=
  ∃ w : Fin k ⊕ Fin (n+1-k) → Fin e → ℝ, ValidLeaf w b ∧ LeafAligned w
def ProbeSuccess (n p e b : ℕ) :=
  ∃ c : Fin n → Fin (2^p), ∀ r, 0<groupSize c r → SolvesLeaf n (groupSize c r) e b

variable {n k p e b : ℕ}

theorem group_bound (c : Fin n → Fin (2^p)) (r) : groupSize c r≤n := by
  simpa [groupSize] using card_le_univ (univ.filter fun x => c x=r)

theorem group_total (c : Fin n → Fin (2^p)) : ∑ r, groupSize c r=n := by
  simp only [groupSize,card_filter]
  rw [sum_comm]
  simp

theorem large_group (hn : 0<n) (c : Fin n → Fin (2^p)) :
    ∃ r, 0<groupSize c r ∧ maxLeaf n p≤groupSize c r := by
  have pp : 0<(2:ℕ)^p := by positivity
  let _ : Nonempty (Fin (2^p)) := ⟨⟨0,pp⟩⟩
  obtain ⟨r,_,h⟩ := exists_max_image univ (groupSize c) univ_nonempty
  have q : n≤2^p*groupSize c r := by
    simpa [group_total] using sum_le_sum h
  refine ⟨r,?_,(ceilDiv_le_iff_le_mul pp).mpr q⟩
  by_contra! g
  rw [Nat.eq_zero_of_le_zero g,mul_zero] at q
  omega

theorem balanced_groups (n p : ℕ) :
    ∃ c : Fin n → Fin (2^p), ∀ r, groupSize c r≤maxLeaf n p := by
  have q : n≤2^p*maxLeaf n p := (ceilDiv_le_iff_le_mul (by positivity : 0<(2:ℕ)^p)).mp le_rfl
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (α:=Fin n) (β:=Fin (2^p) × Fin (maxLeaf n p)) (by simpa using q)
  refine ⟨fun x => (a x).1,fun r => ?_⟩
  let s := univ.filter fun x => (a x).1=r
  have inj : Function.Injective (fun x : s => (a x.val).2) := by
    intro x y h
    exact Subtype.ext (a.injective (Prod.ext
      (((mem_filter.mp x.property).2).trans (mem_filter.mp y.property).2.symm) h))
  change s.card ≤ _
  simpa using Fintype.card_le_of_injective _ inj

theorem leaf_arithmetic (hk : k≤n) (he : 0<e) :
    n+1-k≤e*(b-k) ↔ n+1+(e-1)*k≤e*b := by
  have a : (e-1)*k+k=e*k := by rw [← Nat.succ_mul,show (e-1).succ=e by omega]
  by_cases g : k≤b
  · rw [Nat.mul_sub]
    have t := Nat.mul_le_mul_left e g
    omega
  rw [Nat.sub_eq_zero_of_le (by omega : b≤k),mul_zero]
  have t := Nat.mul_le_mul_left e (by omega : b≤k)
  omega

theorem solved_leaf_iff (pos : 0<k) (hk : k≤n) (he : 0<e) :
    SolvesLeaf n k e b ↔ n+1+(e-1)*k≤e*b := by
  let _ : Nonempty (Fin k) := ⟨⟨0,pos⟩⟩
  let _ : Nonempty (Fin (n+1-k)) := ⟨⟨0,by omega⟩⟩
  unfold SolvesLeaf
  rw [actuator_budget]
  simpa using leaf_arithmetic (b:=b) hk he

theorem probe_success_iff (hn : 0<n) (he : 0<e) :
    ProbeSuccess n p e b ↔ minPrivate n p e≤b := by
  obtain ⟨a,u⟩ := balanced_groups n p
  obtain ⟨r,_,g⟩ := large_group hn a
  have v := g.trans (group_bound a r)
  have cut : minPrivate n p e≤b ↔ n+1+(e-1)*maxLeaf n p≤e*b := by
    rw [←leaf_arithmetic v he,←ceilDiv_le_iff_le_mul he]
    have z : 0<(n+1-maxLeaf n p) ⌈/⌉ e := by
      by_contra! h
      have w := (ceilDiv_le_iff_le_mul he).mp h
      rw [mul_zero] at w
      omega
    unfold minPrivate
    omega
  rw [cut]
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨s,live,large⟩ := large_group hn c
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ large) _)
      ((solved_leaf_iff live (group_bound c s) he).mp (h s live))
  intro h
  exact ⟨a,fun s live => (solved_leaf_iff live (group_bound a s) he).mpr
    (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (u s)) _) h)⟩

theorem five_settings :
    minPrivate 5 0 5=6 ∧ minPrivate 5 1 5=4 ∧
      minPrivate 5 2 5=3 ∧ minPrivate 5 3 5=2 := by decide

theorem three_probes_required :
    ProbeSuccess 5 3 5 2 ∧ ¬ProbeSuccess 5 2 5 2 := by
  simp only [probe_success_iff (by decide : 0<5) (by decide : 0<5)]
  decide
end
end Suspension
