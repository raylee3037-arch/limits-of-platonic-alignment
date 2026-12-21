import Uniform
import GridSharp

/-! The separation as a statement about the same population losses as the
general criteria. No fitted parameter, random corruption or sampling step. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
variable {S U : Type} [Fintype S] [Fintype U]

def pairThreshold (w : Triple S U) (d : ℝ) : Prop :=
  ∀ t : ℝ, (PairOK (weight S) w.x w.y 1 t ↔ d ≤ t) ∧
    (PairOK (weight S) w.y w.z 1 t ↔ d ≤ t) ∧
    (PairOK (weight S) w.z w.x 1 t ↔ d ≤ t)

def threshold (w : Triple S U) (d : ℝ) : Prop :=
  ∀ t : ℝ, (Together (weight S) (obs w) 1 (3*t) ↔ d ≤ t) ∧
    (StarSumOK (weight S) (obs w) 1 (3*t) ↔ centerCost d ≤ t)

omit [Fintype U] in
theorem threshold_of {w : Triple S U} {d : ℝ} (h : flatOpt w d) (hd : d < 3) :
    threshold w d := fun t =>
  ⟨scalar_together h.1 t, scalar_star (center_optimum h.1 hd) t⟩

omit [Fintype U] in
theorem pair_threshold_of {w : Triple S U} {d : ℝ} (h : edgeOpt w d) :
    pairThreshold w d :=
  fun t => ⟨scalar_edge h.1 t,scalar_edge h.2.1 t,scalar_edge h.2.2 t⟩

def matched (w w' : Triple S U) : Prop :=
  (∀ c, Blind.grams (incidence w c) = Blind.grams (incidence w' c)) ∧
  (∀ c, Blind.cuts (incidence w c) = Blind.cuts (incidence w' c)) ∧
  (∀ a b, pairData w a b = pairData w' a b) ∧ allPairsInjective w ∧ allPairsInjective w'

variable {A D : Type} [AddCommGroup A] [Fintype A] [Fintype D] [Nonempty D]

theorem sharp_separation {L : Tour A D} {r : ℝ} (h : Sharp L r) :
    matched (coherent L) (triangle L) ∧
    pairThreshold (coherent L) (2-2*r) ∧ pairThreshold (triangle L) (2-2*r) ∧
    threshold (coherent L) (2-2*r) ∧ threshold (triangle L) (2-r) := by
  obtain ⟨a,b⟩ := same_separate_optima h
  obtain ⟨e,f⟩ := simultaneous_gap h
  exact ⟨⟨twin_grams L,twin_cuts L,fun i j => (same_pair_data L i j).symm,
    cyclic_inj (coherent_cyclic L) (coherent_inj L),
    cyclic_inj (triangle_cyclic L) (triangle_inj L)⟩,
    pair_threshold_of a,pair_threshold_of b,
    threshold_of e (by linarith only [h.nonneg]),threshold_of f (by linarith only [h.nonneg])⟩

def firstWorld (k : ℕ) := coherent (grid (char_three k))
def secondWorld (k : ℕ) := triangle (grid (char_three k))
def low (k : ℕ) : ℝ := 6 / ((3 : ℝ)^(k+1)+2)
def high (k : ℕ) : ℝ := 1 + 3 / ((3 : ℝ)^(k+1)+2)

/-- Every pair alone is optimally aligned to the same positive tolerance.
The three-way discrepancy is exact under both mean pair loss and mean loss to
a white world target. All ranks and complete cut spectra match. -/
theorem grid_separation (k : ℕ) :
    matched (firstWorld k) (secondWorld k) ∧
    pairThreshold (firstWorld k) (low k) ∧ pairThreshold (secondWorld k) (low k) ∧
    threshold (firstWorld k) (low k) ∧ threshold (secondWorld k) (high k) := by
  have e := sharp_separation (grid_sharp (char_three k) (columns_ge k))
  rw [(grid_formula k).1,(grid_formula k).2] at e
  exact e

theorem small_low {ε : ℝ} (he : 0 < ε) : ∃ k, 0 < low k ∧ low k < ε ∧ 1 < high k := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (6/ε) (by norm_num : (1 : ℝ) < 3)
  refine ⟨k,by unfold low; positivity,?_,?_⟩
  · rw [low,div_lt_iff₀ (by positivity),pow_succ]
    rw [div_lt_iff₀ he] at hk
    linarith only [he,hk,mul_pos (by positivity : (0:ℝ) < 3^k) he]
  · exact lt_add_of_pos_right 1 (by positivity)

omit [Fintype U] in
theorem no_exact_edge {w : Triple S U} {d : ℝ} (h : pairThreshold w d) (hd : 0 < d) :
    ¬ Possible (weight S) w.x w.y 1 ∧ ¬ Possible (weight S) w.y w.z 1 ∧
    ¬ Possible (weight S) w.z w.x 1 := by
  have a (x y : S → U) : Possible (weight S) x y 1 ↔ PairOK (weight S) x y 1 0 := by
    simp only [Possible,PairOK,err_zero_iff weight_pos,Function.comp_apply]
  rw [a,a,a,(h 0).1,(h 0).2.1,(h 0).2.2]
  exact ⟨hd.not_ge,hd.not_ge,hd.not_ge⟩

theorem arbitrarily_close {ε : ℝ} (he : 0 < ε) :
    ∃ k, matched (firstWorld k) (secondWorld k) ∧
      0 < low k ∧ low k < ε ∧
      pairThreshold (firstWorld k) (low k) ∧ pairThreshold (secondWorld k) (low k) ∧
      Together (weight _) (obs (firstWorld k)) 1 (3*ε) ∧
      ¬ Together (weight _) (obs (secondWorld k)) 1 3 := by
  obtain ⟨k,hp,hs,hh⟩ := small_low he
  obtain ⟨a,b,c,d,e⟩ := grid_separation k
  refine ⟨k,a,hp,hs,b,c,(d ε).1.mpr hs.le,?_⟩
  simpa only [mul_one] using mt (e 1).1.mp hh.not_ge

end
end Approx
