import Disclosure
/-! From a bound on the tangent of the graph of an initial plane to
the sharp two-branch test after successive operator applications. -/
namespace Suspension
noncomputable section
open Real

def attenuation (a x : ℝ) := (1-√a*x)/√(1+x^2)

theorem attenuation_threshold {x a q : ℝ} (hq : 0≤q) :
    q ≤ attenuation a x ↔
    0≤1-√a*x ∧ q^2*(1+x^2)≤(1-√a*x)^2 := by
  have p : 0 < √(1+x^2) := by positivity
  rw [attenuation,le_div_iff₀ p]
  have e : (q*√(1+x^2))^2=q^2*(1+x^2) := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  rw [← e]
  constructor
  · intro h
    have g : 0≤q*√(1+x^2) := mul_nonneg hq p.le
    exact ⟨g.trans h,pow_le_pow_left₀ g h _⟩
  · rintro ⟨v,h⟩
    by_contra! f
    nlinarith

theorem attenuation_mono {x y a b : ℝ} (hx : 0≤x) (le : x≤y)
    (a_le : a≤b) (ok : 0≤1-√b*y) :
    attenuation b y ≤ attenuation a x := by
  have s : √a*x ≤ √b*y := mul_le_mul (Real.sqrt_le_sqrt a_le) le hx (by positivity)
  have t : √(1+x^2) ≤ √(1+y^2) :=
    Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ hx le 2) _)
  unfold attenuation
  exact div_le_div₀ (by linarith) (sub_le_sub_left s 1) (by positivity) t

theorem worst_tilt {x y a b : ℝ} (hx : 0≤x) (le : x≤y) (a_le : a≤b) :
    ∃ u, 0≤u ∧ u≤y ∧ 0≤attenuation b u ∧
      attenuation b u ≤ max 0 (attenuation a x) := by
  rcases le_total (√b*y) 1 with h|h
  · exact ⟨y,hx.trans le,le_rfl,div_nonneg (by linarith) (Real.sqrt_nonneg _),
      (attenuation_mono hx le a_le (by linarith)).trans (le_max_right _ _)⟩
  have pos : 0<√b := by
    by_contra! f
    have := le_antisymm f (Real.sqrt_nonneg b)
    rw [this] at h
    norm_num at h
  refine ⟨1/√b,by positivity,(div_le_iff₀ pos).mpr (by linarith),?_⟩
  rw [attenuation,mul_div_cancel₀ _ pos.ne',sub_self,zero_div]
  exact ⟨le_rfl,le_max_left _ _⟩

theorem slowest_graph {a b B : ℝ} (ha : 0≤a) (ab : a≤b) (hB : 0≤B) (n : ℕ) :
    ∃ u, 0≤u ∧ u≤B*b^n ∧ 0≤attenuation b u ∧
      attenuation b u≤max 0 (attenuation a (B*a^n)) :=
  worst_tilt (mul_nonneg hB (pow_nonneg ha _))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha ab _) hB) ab

theorem radius_step {c g z d b : ℝ} (large : 1≤2*g)
    (low : c≤z) (high : z≤1) (swing : |d|≤b) (radius : g=c-b) :
    |z+d-2*g|≤g := by
  rw [abs_le] at *
  constructor <;> linarith

theorem terminal_root {q a : ℝ} (pos : 0<a) (low : 0<q) (high : q<1) :
    let x := (1-q^2)/(√a+q*√(1+a-q^2))
    0<x ∧ attenuation a x=q := by
  let v := √(1+a-q^2)
  let d := √a+q*v
  let z := 1-q^2
  have hz : 0<z := by unfold z;nlinarith
  have hv : 0<v := Real.sqrt_pos.mpr (by nlinarith)
  have hd : 0<d := by unfold d;positivity
  have av : v^2=1+a-q^2 := Real.sq_sqrt (by nlinarith)
  have aa : (√a)^2=a := Real.sq_sqrt pos.le
  have e : d^2+z^2=(v+√a*q)^2 := by
    unfold d z
    linear_combination (q^2-1)*av + (1-q^2)*aa
  have t : √(1+(z/d)^2)=(v+√a*q)/d := by
    have z' : 1+(z/d)^2=((v+√a*q)/d)^2 := by field_simp;linarith
    rw [z',Real.sqrt_sq (by positivity)]
  change 0<z/d ∧ attenuation a (z/d)=q
  refine ⟨by positivity,?_⟩
  rw [attenuation,t,div_eq_iff (by positivity)]
  field_simp
  unfold z d
  ring

end
end Suspension
