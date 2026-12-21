import Shapes

/-! A four-cycle or triangle has a reusable bit. A star admits no simultaneous
sixteen-row transversal on the cyclic table. -/
namespace Release
open Finset

def line (x : Word) := z1 x + 2*z2 x + 3*z3 x
def high (v : Digit) := v.val/2
def low (v : Digit) := v.val%2
def fourCode (x : Word) := 2*high (line x) + low (line x)
def triCode (x : Word) := 2*high (line x) + (high (z1 x)+low (z3 x))%2

def different4 (a b c d : ℕ) : Bool :=
  a != b && a != c && a != d && b != c && b != d && c != d

def separated (f : Word → ℕ) (e : Edge) (i j : Digit) : Bool :=
  let g := fun k => f (completeWord e i j k)
  different4 (g 0) (g 1) (g 2) (g 3)

set_option maxHeartbeats 3500000 in
theorem cycle_extractor : ∀ i j : Digit,
    separated fourCode 0 i j && separated fourCode 2 i j &&
    separated fourCode 3 i j && separated fourCode 5 i j := by decide

set_option maxHeartbeats 3500000 in
theorem triangle_extractor : ∀ i j : Digit,
    separated triCode 0 i j && separated triCode 1 i j &&
    separated triCode 3 i j := by decide

set_option maxHeartbeats 4000000 in
theorem high_bit_flat : ∀ e : Edge, ∀ i j : Digit,
    (let f := fun k => high (line (completeWord e i j k))
     f 0 + f 1 + f 2 + f 3 = 2) := by decide

theorem shift_rep : ∀ x : Word, low (z0 (shift x)) = 1-low (z0 x) := by decide

theorem identify_menu : ∀ a b c d e f : Bool,
    (a && b && c || a && d && e || b && d && f || c && e && f) = false ↔
    ((!b && !e) || (!a && !f) || (!c && !d) ||
    (!a && !b && !c) || (!a && !d && !e) || (!b && !d && !f) || (!c && !e && !f)) = true :=
  by decide

theorem star_forbidden (a b c : Equiv.Perm Digit) (v : Digit)
    (rows : ∀ j, v + a j + b j + c j = 0) : False := by
  have f (e : Equiv.Perm Digit) : (∑ j, e j) = 2 := by
    have h := Equiv.sum_comp e (fun x => x)
    exact h.trans (by decide)
  have t := sum_congr (s₁ := univ) rfl (fun j _ => rows j)
  simp only [sum_add_distrib,f,sum_const,card_univ,Fintype.card_fin] at t
  have contra : ∀ w : Digit, (4:ℕ) • w + 2 + 2 + 2 ≠ (4:ℕ) • (0 : Digit) := by decide
  exact contra v t

def ex (i j : Digit) : Digit := ⟨(i.val ^^^ j.val)%4, Nat.mod_lt _ (by decide)⟩
def multW (i : Digit) : Digit :=
  match i with
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | 3 => 1

def splitCell (x : Word) := ex (ex (z1 x) (multW (z2 x))) (multW (multW (z3 x)))

theorem split_early : ∀ x : Word, orient x ≠ 0 →
    orient x = if splitCell x=0 then -1 else 1 := by decide

def fillSplit (e : Edge) (i j k : Digit) : Word :=
  let l := ex (ex i j) k
  match e with
  | 0 => (j,k,l)
  | 1 => (k,j,l)
  | 2 => (k,l,j)
  | 3 => (i,j,k)
  | 4 => (i,k,j)
  | 5 => (k,i,j)

set_option maxHeartbeats 5500000 in
theorem split_one_per_pair : ∀ e : Edge, ∀ i j : Digit,
    (let f := fun k => (splitCell (fillSplit e i j k)).val
     different4 (f 0) (f 1) (f 2) (f 3)) := by decide

end Release
