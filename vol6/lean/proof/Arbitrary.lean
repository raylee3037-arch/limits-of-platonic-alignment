import AllNear
/-! No topology or a priori bound on parameters, heads, or deployed outputs.
The input is the image of the actual training program in excess and deployed
tables. A bounded sublevel is a conclusion in the forward direction. -/
namespace Stable
noncomputable section
open Align Platonic Set
open scoped Classical
variable {I S : Type} [Fintype S] {m : ℕ}

structure Study (S : Type) (m : ℕ) where
  D : Set (ℝ × (S → Vec m))
  nn : ∀ p ∈ D, 0 ≤ p.1
  low : ∀ δ : ℝ, 0 < δ → ∃ p ∈ D, p.1 < δ

def early (A : Study S m) (t : ℝ) := A.D ∩ {p | p.1 < t}
def shownAt (A : Study S m) (t : ℝ) := Prod.snd '' early A t

def boundedAt (A : Study S m) (t : ℝ) :=
  ∃ R : ℝ, ∀ F ∈ shownAt A t, ‖F‖ ≤ R

def zeroOutput (A : Study S m) (t : ℝ) :=
  Prod.snd '' ZeroSet (early A t) Prod.fst

def Independent (A : I → Study S m) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
  ∀ f : I → S → Vec m, (∀ i, f i ∈ shownAt (A i) δ) →
    ∃ H : S → Vec m, ∀ i, ∃ Q : Rotation m, dist (f i) (Q ∘ H) < ε

theorem table_bound {F G : S → Vec m} {Q : Rotation m} (h : dist F (Q ∘ G) < 1) :
    ‖F‖ ≤ 1 + ‖G‖ := by
  refine (pi_norm_le_iff_of_nonneg (add_nonneg zero_le_one (norm_nonneg G))).mpr fun s => ?_
  have one := (dist_pi_lt_iff zero_lt_one).mp h s
  have t := dist_triangle (F s) ((Q ∘ G) s) 0
  rw [dist_zero_right,dist_zero_right,Function.comp_apply,Q.norm_map] at t
  exact t.trans (add_le_add one.le (norm_le_pi_norm G s))

theorem independent_bounded [Nontrivial I] (A : I → Study S m)
    (h : Independent A) : ∃ t : ℝ, 0 < t ∧ ∀ i, boundedAt (A i) t := by
  obtain ⟨t,ht,ok⟩ := h _ (half_pos zero_lt_one)
  have feas : ∀ i, (shownAt (A i) t).Nonempty := by
    intro i
    obtain ⟨p,hp,lt⟩ := (A i).low t ht
    exact ⟨_,p,⟨hp,lt⟩,rfl⟩
  choose a ha using feas
  refine ⟨t,ht,fun i => ?_⟩
  obtain ⟨j,hj⟩ := exists_ne i
  refine ⟨1+‖a j‖,fun F hf => ?_⟩
  let f := fun k => if k = i then F else a k
  have mem : ∀ k, f k ∈ shownAt (A k) t := by
    intro k
    dsimp [f]
    split
    · subst k;exact hf
    exact ha k
  obtain ⟨H,b⟩ := ok f mem
  obtain ⟨_,l⟩ := b i
  obtain ⟨_,r⟩ := b j
  obtain ⟨_,d⟩ := match_close zero_lt_one l r
  simpa [f,hj] using table_bound d

def restrict (A : Study S m) (t : ℝ) (ht : 0 < t) (k : boundedAt A t) :
    Model (ℝ × (S → Vec m)) S m where
  D := early A t
  tight := by
    obtain ⟨R,hR⟩ := k
    apply Bornology.IsBounded.isCompact_closure
    refine isBounded_iff_forall_norm_le.mpr ⟨max t R,fun p hp => ?_⟩
    rw [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg (A.nn p hp.1)]
    exact max_le_max (show p.1 < t from hp.2).le (hR p.2 ⟨p,hp,rfl⟩)
  excess := Prod.fst
  score := continuous_fst
  nn := fun p hp => A.nn p hp.1
  low := by
    intro δ hd
    obtain ⟨p,hp,l⟩ := A.low _ (lt_min ht hd)
    exact ⟨p,⟨hp,(lt_min_iff.mp l).1⟩,(lt_min_iff.mp l).2⟩
  out := Prod.snd
  output := continuous_snd

theorem restricted_iff (A : I → Study S m) (t : ℝ) (ht : 0 < t)
    (k : ∀ i, boundedAt (A i) t) :
    Independent A ↔ AllNear (fun i => restrict (A i) t ht (k i)) := by
  constructor
  · intro h ε he
    obtain ⟨δ,p,g⟩ := h ε he
    refine ⟨δ,p,fun f hf => g f fun i => ?_⟩
    obtain ⟨x,⟨hx,lt⟩,eq⟩ := hf i
    exact ⟨x,⟨hx.1,lt⟩,eq⟩
  intro h ε he
  obtain ⟨δ,p,g⟩ := h ε he
  refine ⟨min t δ,lt_min ht p,fun f hf => g f fun i => ?_⟩
  obtain ⟨x,⟨hx,lt⟩,eq⟩ := hf i
  obtain ⟨l,r⟩ := lt_min_iff.mp (show x.1 < min t δ from lt)
  exact ⟨x,⟨⟨hx,l⟩,r⟩,eq⟩

theorem architecture_iff [Fintype I] [Nontrivial I] (A : I → Study S m) :
    Independent A ↔ ∃ t : ℝ, 0 < t ∧ (∀ i, boundedAt (A i) t) ∧
      OneGram (fun i => zeroOutput (A i) t) := by
  constructor
  · intro h
    obtain ⟨t,ht,k⟩ := independent_bounded A h
    refine ⟨t,ht,k,?_⟩
    exact (allNear_iff _).mp ((restricted_iff A t ht k).mp h)
  rintro ⟨t,ht,k,g⟩
  exact (restricted_iff A t ht k).mpr ((allNear_iff _).mpr g)

end
end Stable
