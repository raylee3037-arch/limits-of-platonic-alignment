import Training
import Mathlib.Tactic.FunProp

/-! The escaping branch occupies an open set of the four independently
trained scalar coordinates. -/
namespace Stable
noncomputable section
open Filter Topology

abbrev R4 := ℝ × ℝ × ℝ × ℝ

def pos4 (p : R4) : Position := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩

def scaled (p : Position) : Scaled :=
  ⟨1/p.q, p.q^3*p.a, p.q*p.c, rad p, p.q^2*(rad p-p.q*p.c), p.l⟩

def strictBox (p : Position) : Prop :=
    5 < p.q ∧ |p.q^3*p.a| < 3 ∧ 0.97 < rad p ∧
    0.5 < p.q^2*(rad p-p.q*p.c) ∧ p.q^2*(rad p-p.q*p.c) < 1.5 ∧
    |p.q*p.l| < 1

theorem box_open : IsOpen {p : R4 | strictBox (pos4 p)} := by
  have q : Continuous (fun p : R4 => (pos4 p).q) := by unfold pos4; fun_prop
  have a : Continuous (fun p : R4 => |(pos4 p).q^3*(pos4 p).a|) := by
    unfold pos4; fun_prop
  have b : Continuous (fun p : R4 => rad (pos4 p)) := by unfold rad pos4; fun_prop
  have e : Continuous (fun p : R4 => (pos4 p).q^2*(rad (pos4 p)-(pos4 p).q*(pos4 p).c)) := by
    unfold rad pos4; fun_prop
  have w : Continuous (fun p : R4 => |(pos4 p).q*(pos4 p).l|) := by
    unfold pos4; fun_prop
  exact (isOpen_lt (continuous_const (y := (5:ℝ))) q).inter
    ((isOpen_lt a (continuous_const (y := (3:ℝ)))).inter
      ((isOpen_lt (continuous_const (y := (0.97:ℝ))) b).inter
        ((isOpen_lt (continuous_const (y := (0.5:ℝ))) e).inter
          ((isOpen_lt e (continuous_const (y := (1.5:ℝ)))).inter
            (isOpen_lt w (continuous_const (y := (1:ℝ))))))))

theorem strict_seed : strictBox ⟨0.012,0.16,6,0.08⟩ := by
  let r := Real.sqrt (1-0.012^2-0.16^2)
  have rp : 0 ≤ r := Real.sqrt_nonneg _
  have rs : r^2 = 1-0.012^2-0.16^2 := Real.sq_sqrt (by norm_num)
  have rl : 0.987 < r := by nlinarith
  have ru : r < 0.988 := by nlinarith
  have d : rad ⟨0.012,0.16,6,0.08⟩ = r := rfl
  rw [strictBox,d]
  norm_num
  repeat' apply And.intro
  all_goals linarith

theorem strict_basin {p : Position} (hp : strictBox p) :
    Basin (scaled p) ∧ decode (scaled p) = p := by
  obtain ⟨q,a,b,e,r,l⟩ := hp
  have qp : 0 < p.q := by linarith
  have bp : 0 < rad p := by linarith
  have t := Real.sqrt_pos.mp bp
  have sq : (rad p)^2 = 1-p.a^2-p.c^2 := Real.sq_sqrt t.le
  have sb : rad p ≤ 1 := by nlinarith [sq_nonneg p.a,sq_nonneg p.c]
  have aa : (1/p.q)^3*(p.q^3*p.a) = p.a := by field_simp
  have cc : (1/p.q)*(p.q*p.c) = p.c := by field_simp
  constructor
  · refine ⟨one_div_pos.mpr qp,?_,a.le,b.le,sb,e.le,r.le,?_,?_,?_⟩
    · dsimp only [scaled]
      rw [div_le_iff₀ qp]
      linarith
    · dsimp only [scaled]
      rw [le_div_iff₀ qp,mul_comm]
      rw [abs_mul,abs_of_pos qp] at l
      exact l.le
    · dsimp only [scaled]
      rw [aa,cc,sq]
      ring
    · dsimp only [scaled]
      field_simp
      ring
  dsimp only [decode,scaled]
  rw [aa,cc,one_div_one_div]

theorem open_training {t : ℝ} (ht : t^2 = 2) (tp : 0 < t) :
    ∀ᶠ u in 𝓝 ((0.012,0.16,6,0.08) : R4),
      Tendsto (fun n => objective t (train t (pos4 u) n)) atTop (𝓝 0) ∧
      Tendsto (fun n => D (train t (pos4 u) n).a) atTop (𝓝 2) ∧
      Tendsto (fun n => (train t (pos4 u) n).q) atTop atTop := by
  refine Filter.Eventually.mono (box_open.mem_nhds strict_seed) ?_
  intro u hu
  have h : strictBox (pos4 u) := hu
  obtain ⟨b,w⟩ := strict_basin h
  simpa only [w] using gd_escape b ht tp

end
end Stable
