import Full
import Mathlib.Tactic.FinCases

/-! Three objects and a decoder given no context argument.
Multiply all scalar outputs in this file by 1/√2 to get unit variance. -/
namespace Relations
open Finset Function
abbrev Item := Fin 3
abbrev Occ := Bool × Item
abbrev Triple := Item → ℝ
abbrev Reports := Bool → Item → ℝ

def oddOne (e : Occ) := if e.1 then e.2.val==0 else e.2.val==1
def port (e : Occ) : Fin 3 := if oddOne e then 0 else if e.2.val==0 then 1 else 2
def reserveBit (e : Occ) : Bool := e.2.val==1
def decodePort (y : Fin 3) (s : Bool) : Item :=
  if s then 1 else if y=2 then 2 else 0

theorem read_port : ∀ e : Occ, decodePort (port e) (reserveBit e)=e.2 := by decide
theorem port_class : ∀ e : Occ, decide (port e=0)=oddOne e := by decide
theorem send_only_needed :
    ∀ i : Item, port (true,i)=port (false,i) ↔ i=2 := by decide
theorem five_pairs : (univ.image (fun e : Occ => (port e,reserveBit e))).card=5 := by decide

noncomputable section
def centered3 (f : Triple) := f 0+f 1+f 2=0
def unit3 (f : Triple) := (f 0)^2+(f 1)^2+(f 2)^2=6
def white3 (f : Reports) := ∀ b, centered3 (f b) ∧ unit3 (f b)
def present (a : Fin 3 → ℝ) (b : Bool) (i : Item) := a (port (b,i))
def req3 (s : ℝ) (b : Bool) (i : Item) :=
  if b then (if i=0 then (2:ℝ) else -1) else (if i=1 then -2*s else s)
def target3 (a : Fin 3 → ℝ) (r : ℝ) := ∀ i, a i = if i=0 then 2*r else -r

theorem port_exact (a : Fin 3 → ℝ) : white3 (present a) ↔
    target3 a 1 ∨ target3 a (-1) := by
  constructor
  · intro h
    have l : a 0+a 2+a 2=0 := (h true).1
    have k : a 1+a 0+a 2=0 := (h false).1
    have v : (a 0)^2+(a 2)^2+(a 2)^2=6 := (h true).2
    have q : a 1=a 2 := by linarith
    have p : a 0= -2*a 2 := by linarith
    rw [p] at v
    have w : (a 2+1)*(a 2-1)=0 := by linarith
    rcases mul_eq_zero.mp w with z|z
    · left
      intro i
      fin_cases i <;> norm_num <;> linarith
    · right
      intro i
      fin_cases i <;> norm_num <;> linarith
  · rintro (h|h) b <;> unfold target3 at h <;> cases b <;>
      norm_num [centered3,unit3,present,port,oddOne,h]

open scoped Classical
variable {Y S : Type}
def retrieves (y : Occ → Y) (s : Occ → S) :=
  ∃ d : Y → S → Item, ∀ e, d (y e) (s e)=e.2

theorem exact_three_symbols [Fintype Y]
    {y : Occ → Y} {s : Occ → Bool} (future : retrieves y s)
    (showA : FactorsThrough oddOne y) : 3 ≤ Fintype.card Y := by
  obtain ⟨d,hd⟩ := future
  let t (i : Item) : Occ := if i=0 then (false,i) else (true,i)
  have ty (i : Item) : (t i).2=i := by unfold t;split <;> rfl
  have no : ∀ i, oddOne (t i)=false := by intro i;fin_cases i <;> rfl
  have y0 (i) : y (t i) ≠ y (true,0) := fun h => by
    have a := (no i).symm.trans (showA h)
    exact Bool.false_ne_true a
  have sep : ¬Injective (fun i => s (t i)) := by
    intro h
    have z := Fintype.card_le_of_injective _ h
    simp [Item] at z
  unfold Injective at sep
  push Not at sep
  obtain ⟨i,j,same,ne⟩ := sep
  have yneq : y (t i) ≠ y (t j) := by
    intro h
    apply ne
    rw [← ty i,← hd,← ty j,← hd,h,same]
  let Z := ({y (t i),y (t j),y (true,0)} : Finset Y)
  have z : Z.card=3 := by
    simp [Z,y0,yneq]
  rw [← z]
  exact card_le_univ _

theorem five_required [Fintype Y] [Fintype S] {y : Occ → Y} {s : Occ → S}
    (future : retrieves y s) (showA : FactorsThrough oddOne y) :
    5 ≤ (univ.image (fun e : Occ => (y e,s e))).card := by
  obtain ⟨d,hd⟩ := future
  let F (e : Occ) := (y e,s e)
  let G (e : Occ) := (oddOne e,e.2)
  have hG : FactorsThrough G F := by
    intro i j h
    have v : y i=y j ∧ s i=s j := Prod.mk.inj h
    apply Prod.ext (showA v.1)
    change i.2=j.2
    rw [← hd i,← hd j,v.1,v.2]
  obtain ⟨f,hf⟩ := (factorsThrough_iff _).mp hG
  have n : (univ.image G).card=5 := by
    unfold G
    decide
  rw [← n,hf,← image_image]
  exact card_image_le

end
end Relations
