import JointBank

/-! Integer certificates for the first bit saved. The transform of the
even part is the cosine coefficient of the original integer table. -/
namespace Relations
open Finset

def cos4 (x : Fin 4) : ℤ := if x=0 then 1 else if x=2 then -1 else 0
def freq (i j : Fin 4) :=
  ∑ a, ∑ b, price2 a b * cos4 (i*a+j*b)

set_option maxHeartbeats 600000 in
theorem freq_window : ∀ i j, 0 ≤ freq i j ∧ freq i j ≤ 24 := by decide

theorem freq_zero : freq 0 0 = 4 ∧ ∀ i, freq i 0 ≤ 4 := by decide

set_option maxHeartbeats 600000 in
theorem freq_columns : ∀ j, 18 * ∑ i, (freq i j)^2 ≤ 23*24^2 := by decide

abbrev ThreeFour := Fin 4 × Fin 4 × Fin 4
def fourWord (z : ThreeFour) : Fin 4 → Fin 4
  | 0 => z.1
  | 1 => z.2.1
  | 2 => z.2.2
  | _ => -(z.1+z.2.1+z.2.2)
def firstCell (z : ThreeFour) := (z.2.1+2*z.2.2+3*(fourWord z 3)).val<2
instance (z : ThreeFour) : Decidable (firstCell z) := by unfold firstCell;infer_instance
def cell32 := univ.filter firstCell
def atIndex (z : ThreeFour) := z.1.val*16+z.2.1.val*4+z.2.2.val
def bitValue (z : ThreeFour) : ℤ :=
  if atIndex z ∈ ([0,5,6,11,23,24,25,30,33,42,44,47,50,51,52,61] : List ℕ)
  then 1 else -1

def bitSum (i a : Fin 4) :=
  ∑ z ∈ cell32, if fourWord z i=a then bitValue z else 0

set_option maxHeartbeats 3000000 in
theorem bit_balance :
    cell32.card=32 ∧ ∀ i a,bitSum i a=0 := by decide

def bitPairSum (i j a b : Fin 4) :=
  ∑ z ∈ cell32, if fourWord z i=a ∧ fourWord z j=b then bitValue z else 0
def pairSquares (i j : Fin 4) := ∑ a,∑ b,(bitPairSum i j a b)^2

set_option maxHeartbeats 5000000 in
theorem bit_energy : ∀ e : Fin 6,
    pairSquares (choiceEdge e).1 (choiceEdge e).2 =
    if e=0 ∨ e=5 then 32 else 0 := by decide

noncomputable section
theorem atomic_trade {z a b : ℝ} (hz : 0≤z) (ha : 0≤a) (hb : 0≤b)
    (ht : 2 ≤ 1+a*z+z*(1+b*Real.sqrt z)) : 1/(1+a+b) ≤ z := by
  rw [div_le_iff₀ (by positivity)]
  rcases le_total z 1 with h|h
  · have hs : Real.sqrt z ≤ 1 := Real.sqrt_le_one.mpr h
    linarith [mul_le_mul_of_nonneg_left hs (mul_nonneg hb hz)]
  · linarith [mul_nonneg hz ha,mul_nonneg hz hb]

end
end Relations
