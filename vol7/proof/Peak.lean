import Serial
import Mathlib.Tactic.IntervalCases
/-! Two copies of the posterior. The local assumptions are the masses
of a fixed displayed unordered pair and a specified ordered pair of
distinct digits. Comparisons use the whole record, including the past. -/
namespace Suspension
noncomputable section
open Finset Real

theorem pair_masses {m u : ℝ} (diff : m/4=1/60) (same : u/8=1/360) :
    m=1/15 ∧ u=1/45 ∧ u<2/60 := by exact ⟨by linarith,by linarith,by linarith⟩

theorem no_single_code {w : ℝ} (all : w/8=1/360) (one : 2/60≤w) : False := by
  linarith

theorem double_slots (a : Fin 60 → ℕ) (twice : ∀ i, 2≤a i)
    (T : ℕ) (space : ∑ i, a i ≤ T) : 120≤T := by
  have h := (sum_le_sum (s:=univ) fun i _ => twice i).trans space
  simpa using h

theorem binary_mix {p q w : ℝ}
    (pw : 0<w) (qw : w<1)
    (a : p=0 ∨ p=1/2 ∨ p=1) (b : q=0 ∨ q=1/2 ∨ q=1)
    (mix : w*p+(1-w)*q=1/2) :
    (p=1/2 ∧ q=1/2) ∨ (w=1/2 ∧ p+q=1 ∧ p≠1/2 ∧ q≠1/2) := by
  rcases a with r|r|r <;> rcases b with s|s|s <;>
    subst p <;> subst q <;> norm_num at * <;> linarith

theorem exact_fraction {f : ℝ} (a : (1-f)/90*2/16=1/2160) : f=2/3 := by
  linarith

theorem twenty_slots (k : ℕ) : (k:ℝ)/20 ≠ 2/3 := by
  intro e
  have h : (3:ℝ)*k=40 := by linarith
  have t : 3*k=40 := by exact_mod_cast h
  omega

theorem first_cut (a : Fin 15 → ℕ) (triple : ∀ i, 3≤a i)
    (T : ℕ) (space : 2*(∑ i, a i) ≤ T) : 90≤T := by
  have h := sum_le_sum (s:=univ) fun i _ => triple i
  simp at h
  omega

theorem switch_cap {p t : ℝ} (hi : p≤1/3)
    (h : t ≤ p*(13/25)+(1-p)*(13/25)^2) : t<2/5 := by
  linarith

def mixedScore (x y : ℝ) := 2/5*x^2+2*(7/75)*x*y+7/25*y^2

theorem mixed_contrast :
    mixedScore 2 1/(2^2+1^2)=169/375 ∧
    (3/4:ℝ)*169/375>1/3 ∧ (3/4:ℝ)*2/5<1/3 ∧ (3/4:ℝ)*23/50<3/8 := by
  norm_num [mixedScore]

theorem masked_score (x y : ℝ) : 2/5*x^2+7/25*y^2 ≤ 2/5*(x^2+y^2) := by
  linarith [sq_nonneg y]

theorem off_diagonal {r : ℝ} (lower : mixedScore 2 1 ≤ r*(2^2+1^2)) :
    1/3 < 3/4*r := by
  unfold mixedScore at lower
  linarith

end
end Suspension
