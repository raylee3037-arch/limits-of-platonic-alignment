import Separation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
/-! Ten settings, six digits, three pairs and one internal bit. All
finite statements use kernel reduction on closed natural computations.
The final moment and cost tests are over the reals. -/
namespace Suspension
noncomputable section
open Finset

abbrev Digit := Fin 6
abbrev Setting := Fin 10
abbrev Public := Setting × Fin 3

def pivot (turns : Bool) (i : Setting) := if turns then i.val%5 else 0

def pairCell (turns : Bool) (i : Setting) (u : Digit) : Fin 3 :=
  if u.val=5 then 0 else
  let d := (u.val+5-pivot turns i)%5
  ⟨min d (5-d),by dsimp [d];omega⟩

def partner (turns : Bool) (i : Setting) (u : Digit) : ℕ :=
  let t := pivot turns i
  if u.val=5 then t else if u.val=t then 5 else (2*t+5-u.val)%5

def slot (turns : Bool) (i : Setting) (u : Digit) : Bool :=
  xor (decide (partner turns i u < u.val)) (decide (5 ≤ i.val))

def showPair (turns : Bool) (x : Setting × Digit) : Public × Bool :=
  ((x.1,pairCell turns x.1 x.2),slot turns x.1 x.2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem slot_injective : ∀ t : Bool, ∀ i : Setting, ∀ u v : Digit,
    pairCell t i u=pairCell t i v → slot t i u=slot t i v → u=v := by
  decide +kernel

theorem exact_cell (t : Bool) : Function.Injective (showPair t) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have g : i=j := congrArg (fun z => z.1.1) h
  subst j
  have e := slot_injective t i u v (congrArg (fun z => z.1.2) h) (congrArg Prod.snd h)
  rw [e]

theorem consumes_all (t : Bool) : Function.Bijective (showPair t) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨exact_cell t,by decide⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem slot_balanced : ∀ t : Bool, ∀ u : Digit, ∀ b : Bool,
    (univ.filter (fun i : Setting => slot t i u=b)).card=5 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem cell_arity : ∀ t : Bool, ∀ r : Public,
    (univ.filter (fun u : Digit => pairCell t r.1 u=r.2)).card=2 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem meeting_count : ∀ u v : Digit,
    (univ.filter (fun r : Public => pairCell true r.1 u=r.2 ∧ pairCell true r.1 v=r.2)).card=
      if u=v then 10 else 2 := by
  decide +kernel

def designMass (_ : Public) : ℝ := 1/30
def designPost (t : Bool) (r : Public) (u : Digit) : ℝ :=
  if pairCell t r.1 u=r.2 then 1/2 else 0

theorem design_row (t : Bool) (r : Public) : ∑ u, designPost t r u=1 := by
  simp only [designPost,← sum_filter,sum_const,cell_arity,nsmul_eq_mul]
  norm_num

theorem design_lists (t : Bool) (r : Public) : Few (designPost t r) 2 := by
  refine ⟨_,(cell_arity t r).le,?_⟩
  intro u hu
  simp only [mem_filter,mem_univ,true_and] at hu
  exact ite_eq_right hu

theorem design_moment : Balanced designMass (designPost true) (2/5) (1/10) := by
  intro u v
  have e (r : Public) :
      designMass r*designPost true r u*designPost true r v =
      if pairCell true r.1 u=r.2 ∧ pairCell true r.1 v=r.2 then (1/120:ℝ) else 0 := by
    unfold designMass designPost
    split_ifs <;> first | norm_num;done | grind
  simp only [e,← sum_filter,sum_const,meeting_count,nsmul_eq_mul]
  by_cases h : u=v <;> norm_num [h]

theorem rotating_pass :
    SafeScore designMass (designPost true) (3/4) (3/8) := by
  refine ⟨2/5,fun f e => (isotropic_energy design_moment f e).le,by norm_num⟩

theorem main_lower {b : ℕ} (h : 3/4*(6:ℝ) < b*(3/4+(6-1)*(3/8))) : 2≤b := by
  by_contra! t
  have e : (b:ℝ)≤1 := by exact_mod_cast (show b≤1 by omega)
  linarith

end
end Suspension
