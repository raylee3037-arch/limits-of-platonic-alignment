import Clock

/-! Deadline accounting. Times are cut boundaries. Opportunity edges have
positive duration. The zero step is included as a regular edge. -/
namespace Release

variable {E : ℕ → ℕ → ℕ → Prop}
inductive Walk (E : ℕ → ℕ → ℕ → Prop) : ℕ → ℕ → Prop where
  | begin : Walk E 0 0
  | step {i j r w} : Walk E i r → E i j w → Walk E j (r+w)

def Feasible (E : ℕ → ℕ → ℕ → Prop) (d : ℕ → ℕ) :=
  ∀ i j w, E i j w → d i + w ≤ d j

theorem path_charge (d : ℕ → ℕ) (ok : Feasible E d) {j r}
    (p : Walk E j r) : r ≤ d j := by
  induction p with
  | begin => exact Nat.zero_le _
  | step _ h ih => exact (Nat.add_le_add_right ih _).trans (ok _ _ _ h)

theorem longest_schedule (d : ℕ → ℕ) (start : d 0 = 0)
    (touch : ∀ j, 0 < j → ∃ i w, i < j ∧ E i j w ∧ d j = d i + w)
    (j : ℕ) : Walk E j (d j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases Nat.eq_zero_or_pos j with e|h
    · rw [e,start]; exact Walk.begin
    · obtain ⟨i,w,lt,edge,eq⟩ := touch j h
      rw [eq]; exact Walk.step (ih i lt) edge

theorem schedule_minimal (d : ℕ → ℕ) (start : d 0 = 0)
    (touch : ∀ j, 0 < j → ∃ i w, i < j ∧ E i j w ∧ d j = d i + w)
    (c : ℕ → ℕ) (ok : Feasible E c) (j : ℕ) : d j ≤ c j :=
  path_charge c ok (longest_schedule d start touch j)

theorem no_early_slot (d : ℕ → ℕ) (ok : Feasible E d)
    (mono : Monotone d) {a b s w i j : ℕ}
    (e : E a b w) (first : i < w) (time : b ≤ s) :
    d a + i < d s + j :=
  lt_of_lt_of_le (Nat.add_lt_add_left first _) ((ok _ _ _ e).trans
    ((mono time).trans (Nat.le_add_right _ _)))

def bill (xs : List Bool) : ℕ := 4*xs.length + xs.count true + 5

theorem end_reserve (xs : List Bool) :
    bill xs = 4*(xs.length + 1) + xs.count true + 1 := by unfold bill; omega

theorem early_slot (xs : List Bool) : bill (true::xs) = 5 + bill xs := by
  simp [bill]
  omega

theorem later_slot (xs : List Bool) : bill (false::xs) = 4 + bill xs := by
  simp [bill]
  omega

def kEntry (a b : Digit) : ℤ :=
  if a=b then (if a.val<2 then 8 else 0)
  else if a.val<2 ∧ b.val<2 then -4
  else if a.val≥2 ∧ b.val≥2 then 0
  else if a.val%2=b.val%2 then -2 else 1

def sixTests (a b c d : Digit) :=
  4*(kEntry a b + kEntry a c + kEntry a d + kEntry b c + kEntry b d + kEntry c d)

set_option maxHeartbeats 3000000 in
theorem external_average : ∀ a b c d : Digit, a+b+c+d=0 →
    sixTests a b c d =
      if (a=0 ∧ b=0 ∧ c=0 ∧ d=0) ∨ (a=1 ∧ b=1 ∧ c=1 ∧ d=1)
      then (6:ℤ)*32 else 0 := by decide

theorem flat_witness : (∑ a, ∑ b, 4*kEntry a b) = 16 := by decide

theorem bounded_test : ∀ a b : Digit, |4*kEntry a b| ≤ 32 := by decide

theorem signed_multiplier {I : Type} [Fintype I] (p old new : I → ℝ)
    (even : ∑ i, p i * old i * (new i - 1) = 0) :
    (∑ i, p i * (old i * new i)) = ∑ i, p i * old i := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, mul_assoc] at even
  exact sub_eq_zero.mp even

theorem claim_probability {I : Type} [Fintype I] (p w : I → ℝ)
    (event : I → Prop) [DecidablePred event] {L δ : ℝ}
    (hp : ∀ i, 0 ≤ p i) (cost : 0 < L)
    (av : ∀ i, (if event i then L else 0) ≤ w i)
    (price : (∑ i, p i*w i) ≤ 1 + δ) :
    (∑ i, if event i then p i else 0) ≤ (1+δ)/L := by
  apply (le_div_iff₀ cost).2
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ => ?_).trans price
  simpa only [ite_mul,zero_mul,mul_ite,mul_zero] using
    mul_le_mul_of_nonneg_left (av i) (hp i)

end Release
