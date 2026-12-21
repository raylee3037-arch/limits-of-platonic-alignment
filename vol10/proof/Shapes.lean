import Clock

/-! The three shapes of a non-full public reply. Both orientations are counted.
Index 0 gives the translated leading coordinate, so the four digits sum to 2. -/
namespace Release

abbrev Edge := Fin 6
def firstPair (e : Edge) (x : Word) : Digit × Digit :=
  let i := z0 x + 2
  let a := z1 x
  let b := z2 x
  let c := z3 x
  match e with
  | 0 => (i,a)
  | 1 => (i,b)
  | 2 => (i,c)
  | 3 => (a,b)
  | 4 => (a,c)
  | 5 => (b,c)

def completeWord (e : Edge) (i j k : Digit) : Word :=
  let l := 2-i-j-k
  match e with
  | 0 => (j,k,l)
  | 1 => (k,j,l)
  | 2 => (k,l,j)
  | 3 => (i,j,k)
  | 4 => (i,k,j)
  | 5 => (k,i,j)

def spare (e : Edge) (x : Word) : Digit :=
  match e with
  | 0 => z2 x
  | 1 => z1 x
  | 2 => z1 x
  | 3 => z3 x
  | 4 => z2 x
  | 5 => z1 x

set_option maxHeartbeats 4500000 in
theorem filling_unique : ∀ e : Edge, ∀ x : Word,
    completeWord e (firstPair e x).1 (firstPair e x).2 (spare e x) = x := by decide

set_option maxHeartbeats 4500000 in
theorem filling_all : ∀ e : Edge, ∀ i j k : Digit,
    firstPair e (completeWord e i j k) = (i,j) ∧
    spare e (completeWord e i j k) = k := by decide

def trip (x : Word) : Bool :=
  let i := z0 x+2
  let a := z1 x
  let b := z2 x
  let c := z3 x
  (a==b && b==c) || (i==a && (a==b || a==c)) || (i==b && b==c)

abbrev Counts := ℕ × ℕ × ℕ × ℕ
def itemCount (x : Word) : Counts :=
  if orient x = 1 then (1,0,0,0) else if orient x = -1 then (0,1,0,0)
  else if trip x then (0,0,1,0) else (0,0,0,1)

def rowCount (e : Edge) (i j : Digit) : Counts :=
  let f := fun k => itemCount (completeWord e i j k)
  f 0 + f 1 + f 2 + f 3

def rowGoal (i j : Digit) : Counts :=
  if i=j then (0,0,2,2)
  else if i-j=2 then (1,1,2,0) else (1,1,0,2)

set_option maxHeartbeats 7000000 in
theorem six_fibers : ∀ e : Edge, ∀ i j : Digit,
    rowCount e i j = rowGoal i j := by decide

def oneDegree (p : Digit × Digit) : ℕ × ℕ × ℕ :=
  if p.1=p.2 then (1,0,0) else if p.1-p.2=2 then (0,1,0) else (0,0,1)

def degrees (x : Word) : ℕ × ℕ × ℕ :=
  let f := fun e => oneDegree (firstPair e x)
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5

set_option maxHeartbeats 4000000 in
theorem word_degrees : ∀ x : Word, degrees x =
    if orient x ≠ 0 then (0,2,4) else if trip x then (3,3,0) else (2,0,4) := by decide

theorem reply_weights : ∀ i j : Digit, ∀ sign : ℤ, 
    (let z := rowGoal i j
     (1+sign)*(z.1:ℤ) + (1-sign)*(z.2.1:ℤ) + z.2.2.1 + z.2.2.2 = 4) := by
  intro i j s
  simp only [rowGoal]
  split_ifs <;> norm_num

end Release
