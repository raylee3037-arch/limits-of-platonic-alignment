import Context

/-! Turn two after-writing choices into a posterior-mass lower bound. A
response with rate r removes mass r from the current cell in the two
directions forced by truthful answers. The remaining conditional law is
flat, including when the waiting event is empty and can be filled arbitrarily. -/
namespace Release
noncomputable section
open Finset Real

def adverse (phase : Bool) (a b : ℝ) : Digit :=
  if phase then (if b < 0 then 1 else 3) else (if a < 0 then 0 else 2)

theorem parity_adverse (p : Bool) (a b : ℝ) :
    (adverse p a b).val % 2 = p.toNat := by
  cases p <;> simp only [adverse,Bool.false_eq_true,ite_false,ite_true] <;> split_ifs <;> decide

theorem loss_adverse (p : Bool) (a b : ℝ) :
    (co (adverse p a b) : ℝ)*a + (si (adverse p a b) : ℝ)*b =
    -(if p then |b| else |a|) := by
  cases p
  · by_cases h : a < 0
    · simp [adverse,h,co,si,abs_of_neg h]
    · simp [adverse,h,co,si,abs_of_nonneg (le_of_not_gt h)]
  · by_cases h : b < 0
    · simp [adverse,h,co,si,abs_of_neg h]
    · simp [adverse,h,co,si,abs_of_nonneg (le_of_not_gt h)]

set_option maxHeartbeats 4500000 in
theorem attainable : ∀ a b c : Digit, (a.val + b.val + c.val) % 2 = 0 →
    ∃ x : Word, l1 x=a ∧ l2 x=b ∧ l3 x=c := by decide

variable {v : Word → ℝ}
theorem even_wall (h : Flat v) (p q r : Bool) (even : (p.toNat+q.toNat+r.toNat)%2=0) :
    (if p then |b1 v| else |a1 v|) + (if q then |b2 v| else |a2 v|) +
    (if r then |b3 v| else |a3 v|) ≤ 1 := by
  let i := adverse p (a1 v) (b1 v)
  let j := adverse q (a2 v) (b2 v)
  let k := adverse r (a3 v) (b3 v)
  have ok : (i.val+j.val+k.val)%2=0 := by
    rw [Nat.add_mod, Nat.add_mod i.val, show i.val%2 = p.toNat from parity_adverse _ _ _,
      show j.val%2 = q.toNat from parity_adverse _ _ _,
      show k.val%2 = r.toNat from parity_adverse _ _ _]
    omega
  obtain ⟨x,hi,hj,hk⟩ := attainable i j k ok
  have E := canonical_expansion h x
  rw [hi,hj,hk] at E
  unfold i j k at E
  linarith only [E,h.nonneg x,loss_adverse p (a1 v) (b1 v),
    loss_adverse q (a2 v) (b2 v),loss_adverse r (a3 v) (b3 v)]

theorem geometry (h : Flat v) :
    |a1 v|+|b1 v|+|a2 v|+|b2 v|+|a3 v|+|b3 v| ≤ 2 ∧
    |a1 v|+|a2 v|+|a3 v| ≤ 1 ∧ |b1 v|+|b2 v| ≤ 1 ∧ |b1 v|+|b3 v| ≤ 1 := by
  have z := even_wall h false false false (by decide)
  have j := even_wall h true true false (by decide)
  have k := even_wall h true false true (by decide)
  have i := even_wall h false true true (by decide)
  simp only [Bool.false_eq_true,ite_false,ite_true] at z i j k
  exact ⟨by linarith,z,by linarith only [j,abs_nonneg (a3 v)],
    by linarith only [k,abs_nonneg (a2 v)]⟩

def request (k : Bool) (x : Word) := if k then other x else orient x
def serves (v : Word → ℝ) (k : Bool) (r : ℝ) : Prop :=
  0 ≤ r ∧ r ≤ 1 ∧ ∃ w : Word → ℝ, Flat w ∧ ∃ d : ℝ,
    ∀ x, v x = (1-r)*w x + r/64 + d*(request k x : ℝ)

def priceSign (k : Bool) : ℤ := if k then 16 else -16

set_option maxHeartbeats 5500000 in
theorem coefficients_ask : ∀ k : Bool,
    (∑ x, request k x * co (l1 x)) = 0 ∧ (∑ x, request k x * si (l1 x)) = priceSign k ∧
    (∑ x, request k x * co (l2 x)) = 0 ∧ (∑ x, request k x * si (l2 x)) = -16 ∧
    (∑ x, request k x * co (l3 x)) = 0 ∧ (∑ x, request k x * si (l3 x)) = -16 := by decide

set_option maxHeartbeats 2500000 in
theorem coefficients_center :
    (∑ x, co (l1 x)) = 0 ∧ (∑ x, si (l1 x)) = 0 ∧
    (∑ x, co (l2 x)) = 0 ∧ (∑ x, si (l2 x)) = 0 ∧
    (∑ x, co (l3 x)) = 0 ∧ (∑ x, si (l3 x)) = 0 := by decide

theorem ask_moment {w : Word → ℝ} {k : Bool} {d r : ℝ}
    (mass : ∀ x, v x = (1-r)*w x + r/64 + d*(request k x : ℝ))
    (f : Word → ℤ) (z : (∑ x, f x) = 0) {m : ℤ} (e : (∑ x, request k x * f x) = m) :
    2*expect v f = (1-r)*(2*expect w f)+2*d*(m:ℝ) := by
  have c : ∑ x, (f x:ℝ) = 0 := by exact_mod_cast z
  have j : ∑ x, (request k x:ℝ)*(f x:ℝ) = (m:ℝ) := by exact_mod_cast e
  unfold expect
  simp only [mass,add_mul,mul_assoc,sum_add_distrib,← mul_sum,c,j]
  ring


theorem waiting_bounds {k : Bool} {r : ℝ} (a : serves v k r) :
    |a1 v| ≤ 1-r ∧ |a2 v| ≤ 1-r ∧ |a3 v| ≤ 1-r ∧
    |b1 v+(if k then b2 v else -b2 v)| ≤ 1-r ∧
    |b1 v+(if k then b3 v else -b3 v)| ≤ 1-r := by
  obtain ⟨_,hr,w,hw,d,mass⟩ := a
  obtain ⟨z1,z2,z3,z4,z5,z6⟩ := coefficients_center
  obtain ⟨e1,e2,e3,e4,e5,e6⟩ := coefficients_ask k
  have t1 : a1 v = (1-r)*a1 w := by simpa [a1] using ask_moment mass _ z1 e1
  have t2 : a2 v = (1-r)*a2 w := by simpa [a2] using ask_moment mass _ z3 e3
  have t3 : a3 v = (1-r)*a3 w := by simpa [a3] using ask_moment mass _ z5 e5
  have s1 : b1 v = (1-r)*b1 w + 2*d*(priceSign k : ℝ) := ask_moment mass _ z2 e2
  have s2 : b2 v = (1-r)*b2 w + 2*d*((-16:ℤ):ℝ) := ask_moment mass _ z4 e4
  have s3 : b3 v = (1-r)*b3 w + 2*d*((-16:ℤ):ℝ) := ask_moment mass _ z6 e6
  obtain ⟨_,T,U,V⟩ := geometry hw
  have ch (x : ℝ) (b : |x| ≤ 1) : |(1-r)*x| ≤ 1-r := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hr)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hr) b
  have sn (x y : ℝ) (t : x = (1-r)*y + 2*d*((-16:ℤ):ℝ)) (u : |b1 w| + |y| ≤ 1) :
      |b1 v + if k then x else -x| ≤ 1-r := by
    have e : b1 v+(if k then x else -x) = (1-r)*(b1 w+(if k then y else -y)) := by
      rw [s1,t]
      cases k <;> norm_num [priceSign] <;> ring
    rw [e]
    refine ch _ ((abs_add_le _ _).trans ?_)
    cases k <;> simpa using u
  rw [t1,t2,t3]
  exact ⟨ch _ (by linarith [abs_nonneg (a2 w),abs_nonneg (a3 w)]),
    ch _ (by linarith [abs_nonneg (a1 w),abs_nonneg (a3 w)]),
    ch _ (by linarith [abs_nonneg (a1 w),abs_nonneg (a2 w)]),
    sn _ _ s2 U,sn _ _ s3 V⟩

theorem late_question_price (h : Flat v) {p q : ℝ}
    (one : serves v false p) (two : serves v true q) :
    (5+(p+q)/2)*log 2 ≤ ent v := by
  obtain ⟨x1,x2,x3,x4,x5⟩ := waiting_bounds one
  obtain ⟨y1,y2,y3,y4,y5⟩ := waiting_bounds two
  exact unknown_memory h (geometry h).1 (by linarith) (by linarith) (by linarith)
    (by simpa [sub_eq_add_neg] using x4) (by simpa [sub_eq_add_neg] using x5)
    (by simpa using y4) (by simpa using y5)

def interior62 (x : Word) : ℤ := 3-co (l1 x)-si (l2 x)-si (l3 x)

set_option maxHeartbeats 4000000 in
theorem interior62_prices : ∀ x : Word,
    interior62 x - 2*(1+orient x) = 1-co (l1 x)+si (l1 x) ∧
    interior62 x - 2*(1+other x) = 1-co (l1 x)-si (l1 x) ∧
    0 ≤ interior62 x - 2*(1+orient x) ∧ 0 ≤ interior62 x - 2*(1+other x) := by decide

set_option maxHeartbeats 1800000 in
theorem interior62_count :
    (univ.filter fun x : Word => 0 < interior62 x).card = 62 := by decide

end
end Release
