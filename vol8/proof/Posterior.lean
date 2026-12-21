import Recovery

/-! For any finite public alphabet, exact operational reduction to sparse
posterior mixtures. The active label and the future questions may differ.
Conservation, reads and centering are imposed on actual positive cells. -/
namespace Relations
noncomputable section
open Finset
open scoped Classical
variable {X Y I D A B : Type} [Fintype X] [Fintype Y]

def joint (p : X → ℝ) (k : Y → X → ℝ) (y : Y) (x : X) := p x * k y x
def mass (j : Y → X → ℝ) (y : Y) := ∑ x, j y x
def post (j : Y → X → ℝ) (y : Y) (x : X) := j y x / mass j y

structure WriteLaw (p : X → ℝ) (k : Y → X → ℝ) : Prop where
  nn : ∀ y x, 0 ≤ k y x
  rows : ∀ x, ∑ y, k y x=1
  live : ∀ y, 0 < mass (joint p k) y

structure MixLaw (p : X → ℝ) (t : Y → ℝ) (v : Y → X → ℝ) : Prop where
  nn : ∀ y x, 0 ≤ v y x
  live : ∀ y, 0 < t y
  total : ∀ y, ∑ x, v y x=1
  bary : ∀ x, ∑ y, t y*v y x = p x

variable {p : X → ℝ} {k j v : Y → X → ℝ} {t : Y → ℝ} {b : ℕ}

theorem mix_of_write (hp : ∀ x, 0 < p x) (h : WriteLaw p k) :
    MixLaw p (mass (joint p k)) (post (joint p k)) := by
  refine ⟨fun y x => div_nonneg (mul_nonneg (hp x).le (h.nn y x)) (h.live y).le,
    h.live,?_,?_⟩
  · intro y
    unfold post
    rw [← sum_div]
    exact div_self (h.live y).ne'
  · intro x
    have z (y : Y) : mass (joint p k) y * post (joint p k) y x = joint p k y x :=
      mul_div_cancel₀ _ (h.live y).ne'
    simp only [z]
    unfold joint
    rw [← mul_sum,h.rows,mul_one]

def revWrite (p : X → ℝ) (t : Y → ℝ) (v : Y → X → ℝ) (y : Y) (x : X) :=
  t y * v y x / p x

theorem write_of_mix (hp : ∀ x, 0 < p x) (h : MixLaw p t v) :
    WriteLaw p (revWrite p t v) ∧ ∀ y x, joint p (revWrite p t v) y x=t y*v y x := by
  have e (y x) : joint p (revWrite p t v) y x=t y*v y x :=
    mul_div_cancel₀ _ (hp x).ne'
  refine ⟨⟨fun y x => div_nonneg (mul_nonneg (h.live y).le (h.nn y x)) (hp x).le,?_,?_⟩,e⟩
  · intro x
    unfold revWrite
    rw [← sum_div,h.bary,div_self (hp x).ne']
  · intro y
    unfold mass
    simp only [e,← mul_sum,h.total,mul_one]
    exact h.live y

omit [Fintype Y] in
theorem scaled_cells (ht : ∀ y, 0<t y) (h : ∀ y x, j y x=t y*v y x)
    (now : X → A) (d : D → X → ℝ) :
    (Reads now j ∧ Neutral d j ∧ Slots j b) ↔ (Reads now v ∧ Neutral d v ∧ Slots v b) := by
  have same (y x) : 0<j y x ↔ 0<v y x := by rw [h,mul_pos_iff_of_pos_left (ht y)]
  have a : Reads now j ↔ Reads now v := by simp only [Reads,same]
  have c : Neutral d j ↔ Neutral d v := by
    apply forall_congr'
    intro y
    apply forall_congr'
    intro i
    simp only [h,mul_assoc,← mul_sum,mul_eq_zero,(ht y).ne',false_or]
  exact and_congr a (and_congr c (slot_transfer same))

theorem posterior_price (p : X → ℝ) (hp : ∀ x, 0 < p x) (ask : X → I → B)
    (sep : Function.Injective ask) (now : X → A) (d : D → X → ℝ) (b : ℕ) :
    (∃ k : Y → X → ℝ, WriteLaw p k ∧ Reads now (joint p k) ∧ Neutral d (joint p k) ∧
        Later ask (joint p k) b) ↔
    ∃ (t : Y → ℝ) (v : Y → X → ℝ), MixLaw p t v ∧ Reads now v ∧ Neutral d v ∧ Slots v b := by
  constructor
  · rintro ⟨k,h,g⟩
    have z := mix_of_write hp h
    refine ⟨_,_,z,?_⟩
    have e (y x) : joint p k y x=mass (joint p k) y*post (joint p k) y x :=
      (mul_div_cancel₀ _ (h.live y).ne').symm
    rw [later_iff ask sep (occurs_of_sum h.live)] at g
    exact (scaled_cells z.live e now d).mp g
  · rintro ⟨t,v,h,g⟩
    obtain ⟨r,e⟩ := write_of_mix hp h
    refine ⟨_,r,?_⟩
    rw [later_iff ask sep (occurs_of_sum r.live)]
    exact (scaled_cells h.live e now d).mpr g

end
end Relations
