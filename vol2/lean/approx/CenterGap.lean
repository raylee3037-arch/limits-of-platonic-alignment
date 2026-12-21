import SimultaneousGap
import Mathlib.Tactic.FieldSimp

/-! For scalar outputs the optimal average error to a white world target can
also be recovered exactly from the optimum among the three pairs. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
open scoped BigOperators
variable {S U : Type} [Fintype S]

def centerError (p u v w : S → ℝ) : ℝ :=
  (energy (p-u) + energy (p-v) + energy (p-w)) / 3

def centers (w : Triple S U) : Set ℝ :=
  {b | ∃ (p : S → ℝ) (f g h : U → ℝ), unit p ∧ unit (f ∘ w.x) ∧ unit (g ∘ w.y) ∧
    unit (h ∘ w.z) ∧ centerError p (f ∘ w.x) (g ∘ w.y) (h ∘ w.z) = b}

def centerCost (b : ℝ) := 2 - 2/3 * √(9 - 3*b)

theorem aggregate_energy {w : Triple S U} {f g h : U → ℝ}
    (hf : unit (f ∘ w.x)) (hg : unit (g ∘ w.y)) (hh : unit (h ∘ w.z)) :
    energy (f ∘ w.x + (g ∘ w.y + h ∘ w.z)) = 9 - 3 * threeError w f g h := by
  rw [energy_plus,energy_plus,dot_plus,threeError,residual_eq hf hg,
    residual_eq hg hh,residual_eq hh hf,dot_swap (h ∘ w.z) (f ∘ w.x),hf.2,hg.2,hh.2]
  ring

theorem center_eq {p u v w : S → ℝ} (hp : unit p) (hu : unit u)
    (hv : unit v) (hw : unit w) :
    centerError p u v w = 2 - 2/3 * dotM p (u+(v+w)) := by
  simp only [centerError,energy_minus,dot_plus,hp.2,hu.2,hv.2,hw.2]
  ring

theorem dot_scale (p u : S → ℝ) (c : ℝ) :
    dotM (fun a => c * p a) u = c * dotM p u := by
  simp only [dotM,mul_expect,mul_assoc]

theorem unit_support {p : S → ℝ} (hp : unit p) (u : S → ℝ) :
    dotM p u ≤ √(energy u) := by
  have e := energy_nonneg (u - (fun a => dotM p u * p a))
  rw [energy_minus,energy_mul,dot_swap u,dot_scale,hp.2] at e
  exact Real.le_sqrt_of_sq_le (by linarith only [e])

theorem normalize_score {u : S → ℝ} (hu : 𝔼 a, u a = 0) (he : 0 < energy u) :
    ∃ p, unit p ∧ dotM p u = √(energy u) := by
  refine ⟨fun a => (1 / √(energy u)) * u a,⟨?_,?_⟩,?_⟩
  · rw [← mul_expect,hu,mul_zero]
  · rw [energy_mul,div_pow,one_pow,Real.sq_sqrt he.le,one_div,inv_mul_cancel₀ he.ne']
  · rw [dot_scale,← show energy u = dotM u u from rfl,one_div,← div_eq_inv_mul,div_eq_iff
      (Real.sqrt_pos.mpr he).ne',← sq,Real.sq_sqrt he.le]

theorem center_optimum {w : Triple S U} {b : ℝ} (hb : IsLeast (values w) b)
    (hp : b < 3) : IsLeast (centers w) (centerCost b) := by
  constructor
  · obtain ⟨f,g,h,hf,hg,hh,e⟩ := hb.1
    let u := f ∘ w.x + (g ∘ w.y + h ∘ w.z)
    have hu : 𝔼 a, u a = 0 := by
      simp only [u,Pi.add_apply,expect_add_distrib,hf.1,hg.1,hh.1,add_zero]
    have he : energy u = 9 - 3*b := by rw [← e]; exact aggregate_energy hf hg hh
    obtain ⟨p,hp',hp''⟩ := normalize_score hu (by linarith only [hp,he])
    refine ⟨p,f,g,h,hp',hf,hg,hh,?_⟩
    rw [center_eq hp' hf hg hh,centerCost,← he,← hp'']
  · rintro _ ⟨p,f,g,h,hp',hf,hg,hh,rfl⟩
    have h' := hb.2 (show threeError w f g h ∈ values w from ⟨f,g,h,hf,hg,hh,rfl⟩)
    have hle := (unit_support hp' (f ∘ w.x + (g ∘ w.y + h ∘ w.z))).trans
      (Real.sqrt_le_sqrt (show energy (f ∘ w.x + (g ∘ w.y + h ∘ w.z)) ≤ 9 - 3*b by
        rw [aggregate_energy hf hg hh]
        linarith only [h']))
    rw [center_eq hp' hf hg hh,centerCost]
    linarith only [hle]

variable {A D : Type} [AddCommGroup A] [Fintype A] [Fintype D] [Nonempty D]
  (L : Tour A D)

theorem center_gap {r : ℝ} (hr : Sharp L r) :
    IsLeast (centers (coherent L)) (centerCost (2-2*r)) ∧
    IsLeast (centers (triangle L)) (centerCost (2-r)) := by
  obtain ⟨a,b⟩ := simultaneous_gap hr
  exact ⟨center_optimum a.1 (by linarith only [hr.nonneg]),
    center_optimum b.1 (by linarith only [hr.nonneg])⟩

end
end Approx
