import Binary
import Menu
import Early

/-! One record must support both possible questions when the controller
learns the requested relation after writing. The last theorem prices this
constraint, in nats, for the physical posterior on the 64 triples. -/
namespace Release
noncomputable section
open Finset Real
def change (x : Word) : Word := (x.1+1,x.2.1-1,x.2.2-1)
def other (x : Word) := orient (change x)

set_option maxHeartbeats 2500000 in
theorem changed_contrast : ∀ x : Word, other x = orient x + si (l1 x) := by decide

set_option maxHeartbeats 2500000 in
theorem split_other : ∀ x : Word, other x ≠ 0 →
    other x = if splitCell x=2 then 1 else -1 := by decide

theorem incompatible_record (v : Word → ℝ) (h : Flat v)
    {s : ℤ} (hs : s=1 ∨ s= -1) (ok : Only v s)
    (w : Word → ℝ) (miss : ∃ x, orient x = 0 ∧ w x = 0)
    (t : ℝ) (bound : ∀ x, t * v x ≤ w x) : t ≤ 0 := by
  obtain ⟨x,eq,z⟩ := miss
  have k := bound x
  rw [early_tie h hs ok eq,z] at k
  linarith

theorem other_misses_tie : ∀ s : ℤ, s=1 ∨ s= -1 →
    ∃ x : Word, orient x = 0 ∧ 1+s*other x = 0 := by
  rintro s (rfl|rfl)
  · exact ⟨(0,0,1),by decide,by decide⟩
  · exact ⟨(0,0,3),by decide,by decide⟩

theorem answer_bounds {p m t r : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ m)
    (hr : 0 ≤ r) (total : r ≤ p+m) (cap : r ≤ t) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a ≤ p ∧ b ≤ m ∧ a+b ≤ t ∧ a+b = r := by
  refine ⟨min p r,r-min p r,le_min hp hr,sub_nonneg.mpr (min_le_right _ _),
    min_le_left _ _,?_,by linarith,by ring⟩
  rcases le_total p r with h|h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

def a1 (v : Word → ℝ) := 2*expect v (fun x => co (l1 x))
def b1 (v : Word → ℝ) := 2*expect v (fun x => si (l1 x))
def a2 (v : Word → ℝ) := 2*expect v (fun x => co (l2 x))
def b2 (v : Word → ℝ) := 2*expect v (fun x => si (l2 x))
def a3 (v : Word → ℝ) := 2*expect v (fun x => co (l3 x))
def b3 (v : Word → ℝ) := 2*expect v (fun x => si (l3 x))

variable {v : Word → ℝ}

theorem canonical_expansion (h : Flat v) :
    Expanded v (a1 v) (b1 v) (a2 v) (b2 v) (a3 v) (b3 v) := by
  intro x
  have z := residual_zero h x
  have key (y : Word) : (if x=y then (64:ℝ) else 0) =
      1 + (residual (x-y) : ℝ) + 2*(dotTerms x y : ℝ) := by
    exact_mod_cast point_identity x y
  have T := sum_congr (s₁:=univ) rfl (fun y _ => congrArg (v y * ·) (key y))
  unfold a1 a2 a3 b1 b2 b3
  unfold expect at *
  simp only [dotTerms, Int.cast_add, Int.cast_mul, mul_ite, mul_zero,
    sum_ite_eq, mem_univ, ite_true, mul_add, mul_one, sum_add_distrib,h.one,z] at T
  simp only [mul_left_comm (v _) (2:ℝ),
    mul_left_comm (v _) (Int.cast _ : ℝ), ← mul_sum] at T
  linarith only [T]

theorem six_energy (h : Flat v) :
    (∑ x, tilt v x ^ 2)/64 =
    ((a1 v)^2+(b1 v)^2+(a2 v)^2+(b2 v)^2+(a3 v)^2+(b3 v)^2)/2 := by
  have u : ∑ x, tilt v x = 0 := by
    simp only [tilt,sum_sub_distrib,← mul_sum,h.one,sum_const,card_univ,
      Fintype.card_prod,Fintype.card_fin]
    norm_num
  have z (x : Word) : tilt v x ^ 2 = 64*(v x * tilt v x)-tilt v x := by
    unfold tilt;ring
  simp only [z,sum_sub_distrib,← mul_sum,u]
  have step (x : Word) : v x * tilt v x =
      v x*(co (l1 x):ℝ)*a1 v + v x*(si (l1 x):ℝ)*b1 v +
      v x*(co (l2 x):ℝ)*a2 v + v x*(si (l2 x):ℝ)*b2 v +
      v x*(co (l3 x):ℝ)*a3 v + v x*(si (l3 x):ℝ)*b3 v := by
    unfold tilt
    rw [canonical_expansion h x]
    ring
  simp only [step,sum_add_distrib,← sum_mul]
  unfold a1 a2 a3 b1 b2 b3 expect
  ring

theorem cross_caps {x y p q : ℝ} (diff : |x-y| ≤ 1-p) (add : |x+y| ≤ 1-q) :
    |x| ≤ 1-(p+q)/2 ∧ |y| ≤ 1-(p+q)/2 := by
  simp only [abs_le] at *
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem cap_square {x m : ℝ} (h : |x| ≤ m) : x^2 ≤ |x| * m := by
  rw [← sq_abs x,sq]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem six_cap {a b c d e f p q : ℝ}
    (l1cap : |a|+|b|+|c|+|d|+|e|+|f| ≤ 2)
    (h1 : |a| ≤ 1-(p+q)/2) (h2 : |c| ≤ 1-(p+q)/2) (h3 : |e| ≤ 1-(p+q)/2)
    (s1 : |b-d| ≤ 1-p) (s2 : |b-f| ≤ 1-p)
    (s3 : |b+d| ≤ 1-q) (s4 : |b+f| ≤ 1-q) :
    (a^2+b^2+c^2+d^2+e^2+f^2)/2 ≤ 1-(p+q)/2 := by
  obtain ⟨hb,hd⟩ := cross_caps s1 s3
  have hf := (cross_caps s2 s4).2
  have pos := (abs_nonneg _).trans h1
  linarith only [cap_square h1,cap_square hb,cap_square h2,cap_square hd,cap_square h3,
    cap_square hf,mul_le_mul_of_nonneg_right l1cap pos]

theorem unknown_memory (h : Flat v) {p q : ℝ}
    (budget : |a1 v|+|b1 v|+|a2 v|+|b2 v|+|a3 v|+|b3 v| ≤ 2)
    (u : |a1 v| ≤ 1-(p+q)/2) (w : |a2 v| ≤ 1-(p+q)/2)
    (z : |a3 v| ≤ 1-(p+q)/2)
    (s1 : |b1 v-b2 v| ≤ 1-p) (s2 : |b1 v-b3 v| ≤ 1-p)
    (s3 : |b1 v+b2 v| ≤ 1-q) (s4 : |b1 v+b3 v| ≤ 1-q) :
    (5+(p+q)/2)*log 2 ≤ ent v := by
  have cap := six_cap budget u w z s1 s2 s3 s4
  rw [← six_energy h] at cap
  have pos : 0 ≤ log 2 := log_nonneg (by norm_num)
  linarith only [paired_entropy h,mul_le_mul_of_nonneg_left cap pos]

theorem forced_all_states (zero : ∑ x, tilt v x ^ 2 ≤ 0) (x : Word) :
    v x = 1/64 := by
  have hz := single_le_sum (s:=univ) (f:=fun y => tilt v y ^ 2)
    (fun y _ => sq_nonneg _) (mem_univ x)
  have he := le_antisymm (hz.trans zero) (sq_nonneg (tilt v x))
  have k := sq_eq_zero_iff.mp he
  unfold tilt at k
  linarith only [k]

end
end Release
