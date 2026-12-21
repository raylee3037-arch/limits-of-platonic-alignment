import Information

/-! Characters and exact pair-reconstruction identity on the 64 input triples. -/
namespace Release

abbrev Digit := Fin 4
abbrev Word := Digit × Digit × Digit

def z0 (x : Word) : Digit := -(x.1+x.2.1+x.2.2)
def z1 (x : Word) := x.1
def z2 (x : Word) := x.2.1
def z3 (x : Word) := x.2.2

def l1 (x : Word) := 2*x.1+x.2.1-x.2.2
def l2 (x : Word) := 2*x.2.1+x.2.2-x.1
def l3 (x : Word) := 2*x.2.2+x.1-x.2.1

def co (i : Digit) : ℤ := if i=0 then 1 else if i=2 then -1 else 0
def si (i : Digit) : ℤ := if i=1 then 1 else if i=3 then -1 else 0
def invSign (a b : Digit) : ℤ := if a=b then 0 else if a<b then 1 else -1
def orient (x : Word) : ℤ :=
  let a := x.1
  let b := x.2.1
  let c := x.2.2
  let d : Digit := 2-a-b-c
  invSign a b * invSign a c * invSign b c * invSign a d * invSign b d * invSign c d

set_option maxHeartbeats 1500000 in
theorem sign_is_character : ∀ x : Word,
    si (l1 x) + si (l2 x) + si (l3 x) = -2 * orient x := by decide

theorem phase_difference : ∀ a b : Digit,
    co (a-b) = co a*co b + si a*si b := by decide

def singleK (a : Digit) : ℤ := (if a=0 then 4 else 0) - 1
def pairK (a b : Digit) : ℤ := (if a=0 ∧ b=0 then 16 else 0) - 1
def residual (x : Word) : ℤ :=
  let a := z0 x
  let b := z1 x
  let c := z2 x
  let d := z3 x
  pairK a b + pairK a c + pairK a d + pairK b c + pairK b d + pairK c d
    - 2*(singleK a + singleK b + singleK c + singleK d)
    - (singleK (a+b) + singleK (a+c) + singleK (a+d))

set_option maxHeartbeats 2500000 in
theorem fourier_inverse : ∀ x : Word,
    (if x=(0,0,0) then (64:ℤ) else 0) =
      1 + residual x + 2*(co (l1 x) + co (l2 x) + co (l3 x)) := by decide

theorem z0_sub (x y : Word) : z0 (x-y) = z0 x - z0 y := by
  simp only [z0, Prod.fst_sub, Prod.snd_sub]
  abel

theorem l1_sub (x y : Word) : l1 (x-y) = l1 x - l1 y := by
  simp only [l1, Prod.fst_sub, Prod.snd_sub,mul_sub]
  abel

theorem l2_sub (x y : Word) : l2 (x-y) = l2 x - l2 y := by
  simp only [l2, Prod.fst_sub, Prod.snd_sub,mul_sub]
  abel

theorem l3_sub (x y : Word) : l3 (x-y) = l3 x - l3 y := by
  simp only [l3, Prod.fst_sub, Prod.snd_sub,mul_sub]
  abel

def shift (x : Word) : Word := x + (1,1,1)

set_option maxHeartbeats 2000000 in
theorem flip_contrasts : ∀ x : Word,
    co (l1 (shift x)) = -co (l1 x) ∧ si (l1 (shift x)) = -si (l1 x) ∧
    co (l2 (shift x)) = -co (l2 x) ∧ si (l2 (shift x)) = -si (l2 x) ∧
    co (l3 (shift x)) = -co (l3 x) ∧ si (l3 (shift x)) = -si (l3 x) ∧
    orient (shift x) = -orient x ∧ shift (shift (shift (shift x))) = x := by decide

def dotTerms (x y : Word) : ℤ :=
  co (l1 x)*co (l1 y) + si (l1 x)*si (l1 y) +
  (co (l2 x)*co (l2 y) + si (l2 x)*si (l2 y)) +
  (co (l3 x)*co (l3 y) + si (l3 x)*si (l3 y))

theorem point_identity (x y : Word) :
    (if x=y then (64:ℤ) else 0) = 1 + residual (x-y) + 2*dotTerms x y := by
  have h := fourier_inverse (x-y)
  change (if x-y=0 then (64:ℤ) else 0) = _ at h
  simpa only [sub_eq_zero, l1_sub, l2_sub, l3_sub, phase_difference, dotTerms] using h

end Release
