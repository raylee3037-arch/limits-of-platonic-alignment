import Posterior

/-! Exact conditional law forced by one truthful early decision. -/
namespace Release
noncomputable section

def Only (v : Word → ℝ) (s : ℤ) : Prop :=
  ∀ x, orient x = -s → v x = 0

variable {v : Word → ℝ}

theorem lock_coefficients {a b c d e f : ℝ} (h : Expanded v a b c d e f)
    {s : ℤ} (hs : s=1 ∨ s= -1) (ok : Only v s) :
    a=0 ∧ c=0 ∧ e=0 ∧ b= -(s:ℝ)/2 ∧ d= -(s:ℝ)/2 ∧ f= -(s:ℝ)/2 := by
  rcases hs with hs|hs <;> subst s
  · have p0 := h (0,1,3)
    rw [ok (0,1,3) (by decide)] at p0
    change 64 * (0:ℝ) = 1 + ((-1:ℤ):ℝ)*a + ((0:ℤ):ℝ)*b + ((0:ℤ):ℝ)*c + ((1:ℤ):ℝ)*d + ((0:ℤ):ℝ)*e + ((1:ℤ):ℝ)*f at p0
    have p1 := h (0,2,1)
    rw [ok (0,2,1) (by decide)] at p1
    change 64 * (0:ℝ) = 1 + ((0:ℤ):ℝ)*a + ((1:ℤ):ℝ)*b + ((0:ℤ):ℝ)*c + ((1:ℤ):ℝ)*d + ((1:ℤ):ℝ)*e + ((0:ℤ):ℝ)*f at p1
    have p2 := h (0,3,2)
    rw [ok (0,3,2) (by decide)] at p2
    change 64 * (0:ℝ) = 1 + ((0:ℤ):ℝ)*a + ((1:ℤ):ℝ)*b + ((1:ℤ):ℝ)*c + ((0:ℤ):ℝ)*d + ((0:ℤ):ℝ)*e + ((1:ℤ):ℝ)*f at p2
    have p3 := h (1,0,2)
    rw [ok (1,0,2) (by decide)] at p3
    change 64 * (0:ℝ) = 1 + ((1:ℤ):ℝ)*a + ((0:ℤ):ℝ)*b + ((0:ℤ):ℝ)*c + ((1:ℤ):ℝ)*d + ((0:ℤ):ℝ)*e + ((1:ℤ):ℝ)*f at p3
    have p4 := h (1,2,3)
    rw [ok (1,2,3) (by decide)] at p4
    change 64 * (0:ℝ) = 1 + ((0:ℤ):ℝ)*a + ((1:ℤ):ℝ)*b + ((-1:ℤ):ℝ)*c + ((0:ℤ):ℝ)*d + ((0:ℤ):ℝ)*e + ((1:ℤ):ℝ)*f at p4
    have p5 := h (1,3,0)
    rw [ok (1,3,0) (by decide)] at p5
    change 64 * (0:ℝ) = 1 + ((0:ℤ):ℝ)*a + ((1:ℤ):ℝ)*b + ((0:ℤ):ℝ)*c + ((1:ℤ):ℝ)*d + ((-1:ℤ):ℝ)*e + ((0:ℤ):ℝ)*f at p5
    norm_num at p0 p1 p2 p3 p4 p5 ⊢
    refine ⟨by linarith, ?_⟩
    refine ⟨by linarith, ?_⟩
    refine ⟨by linarith, ?_⟩
    refine ⟨by linarith, ?_⟩
    constructor <;> linarith
  · have p0 := h (0,1,2)
    rw [ok (0,1,2) (by decide)] at p0
    change 64 * (0:ℝ) = 1 + ((0:ℤ):ℝ)*a + ((-1:ℤ):ℝ)*b + ((1:ℤ):ℝ)*c + ((0:ℤ):ℝ)*d + ((0:ℤ):ℝ)*e + ((-1:ℤ):ℝ)*f at p0
    have p1 := h (0,2,3)
    rw [ok (0,2,3) (by decide)] at p1
    change 64 * (0:ℝ) = 1 + ((0:ℤ):ℝ)*a + ((-1:ℤ):ℝ)*b + ((0:ℤ):ℝ)*c + ((-1:ℤ):ℝ)*d + ((1:ℤ):ℝ)*e + ((0:ℤ):ℝ)*f at p1
    have p2 := h (0,3,1)
    rw [ok (0,3,1) (by decide)] at p2
    change 64 * (0:ℝ) = 1 + ((-1:ℤ):ℝ)*a + ((0:ℤ):ℝ)*b + ((0:ℤ):ℝ)*c + ((-1:ℤ):ℝ)*d + ((0:ℤ):ℝ)*e + ((-1:ℤ):ℝ)*f at p2
    have p3 := h (1,0,3)
    rw [ok (1,0,3) (by decide)] at p3
    change 64 * (0:ℝ) = 1 + ((0:ℤ):ℝ)*a + ((-1:ℤ):ℝ)*b + ((-1:ℤ):ℝ)*c + ((0:ℤ):ℝ)*d + ((0:ℤ):ℝ)*e + ((-1:ℤ):ℝ)*f at p3
    have p4 := h (1,2,0)
    rw [ok (1,2,0) (by decide)] at p4
    change 64 * (0:ℝ) = 1 + ((1:ℤ):ℝ)*a + ((0:ℤ):ℝ)*b + ((0:ℤ):ℝ)*c + ((-1:ℤ):ℝ)*d + ((0:ℤ):ℝ)*e + ((-1:ℤ):ℝ)*f at p4
    have p5 := h (1,3,2)
    rw [ok (1,3,2) (by decide)] at p5
    change 64 * (0:ℝ) = 1 + ((0:ℤ):ℝ)*a + ((-1:ℤ):ℝ)*b + ((0:ℤ):ℝ)*c + ((-1:ℤ):ℝ)*d + ((-1:ℤ):ℝ)*e + ((0:ℤ):ℝ)*f at p5
    norm_num at p0 p1 p2 p3 p4 p5 ⊢
    refine ⟨by linarith, ?_⟩
    refine ⟨by linarith, ?_⟩
    refine ⟨by linarith, ?_⟩
    refine ⟨by linarith, ?_⟩
    constructor <;> linarith
theorem truthful_density (h : Flat v) {s : ℤ} (hs : s=1 ∨ s= -1)
    (ok : Only v s) (x : Word) :
    64*v x = 1 + (s:ℝ) * (orient x:ℝ) := by
  obtain ⟨a,b,c,d,e,f,F⟩ := flat_expansion h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := lock_coefficients F hs ok
  have k : (si (l1 x):ℝ) + (si (l2 x):ℝ) + (si (l3 x):ℝ) =
      -2 * (orient x:ℝ) := by exact_mod_cast sign_is_character x
  rw [F]
  linarith only [congrArg (fun a => (s:ℝ)*a) k]

theorem early_tie (h : Flat v) {s : ℤ} (hs : s=1 ∨ s= -1)
    (ok : Only v s) {x : Word} (tie : orient x = 0) : v x = 1/64 := by
  have e := truthful_density h hs ok x
  rw [tie,Int.cast_zero,mul_zero] at e
  linarith

theorem early_strict (h : Flat v) {s : ℤ} (hs : s=1 ∨ s= -1)
    (ok : Only v s) {x : Word} (hit : orient x = s) : v x = 1/32 := by
  have e := truthful_density h hs ok x
  rw [hit] at e
  rcases hs with rfl|rfl <;> norm_num at e <;> linarith

open Finset
set_option maxHeartbeats 2500000 in
theorem sign_counts :
    (univ.filter fun x : Word => orient x = 0).card = 40 ∧
    (univ.filter fun x : Word => orient x = 1).card = 12 ∧
    (univ.filter fun x : Word => orient x = -1).card = 12 := by decide

theorem early_tie_mass (h : Flat v) {s : ℤ} (hs : s=1 ∨ s= -1)
    (ok : Only v s) :
    (∑ x ∈ univ.filter (fun x : Word => orient x = 0), v x) = 5/8 := by
  have e := sum_congr (s₁ := univ.filter (fun x : Word => orient x = 0)) rfl
    (fun _ hx => early_tie h hs ok (mem_filter.mp hx).2)
  rw [e,sum_const,sign_counts.1,nsmul_eq_mul]
  norm_num

set_option maxHeartbeats 3000000 in
theorem early_support (h : Flat v) {s : ℤ} (hs : s=1 ∨ s= -1)
    (ok : Only v s) : (univ.filter fun x => 0 < v x).card = 52 := by
  have e : (univ.filter fun x => 0 < v x) =
      univ.filter (fun x : Word => 0 < 1+s*orient x) := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    rw [← mul_pos_iff_of_pos_left (show (0:ℝ) < 64 by norm_num),truthful_density h hs ok]
    exact_mod_cast Iff.rfl
  rw [e]
  rcases hs with rfl|rfl <;> decide

end
end Release
