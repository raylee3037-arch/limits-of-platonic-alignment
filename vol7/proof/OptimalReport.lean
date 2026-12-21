import Relay
import RelayValue

/-! Reduce every admissible local release to the one-dimensional curve.
The two posterior moments need not come from a deterministic policy. -/
namespace Suspension
open Real Set
noncomputable section

def reportT (u : ℝ) := (1+2*u-2*u^2)/(2+u-u^2)
def reportA (u : ℝ) := u/(1+u)
def reportV (T a : ℝ) := (a+(2*T*(1-a)-a)/√(1+4*T^2))/2

theorem report_conflict {T a b : ℝ} (price : 0≤1-2*(a+b)+3*a*b)
    (sum : a+b=T) (h : T≤1) : T≤2/3 := by
  by_contra! t
  have r : (3*T-2)*(2-T)>0 := mul_pos (by linarith) (by linarith)
  subst T
  nlinarith only [r,price,sq_nonneg (a-b)]

theorem report_interval {T : ℝ} (lo : 1/2≤T) (hi : T≤2/3) :
    ∃ u∈Icc (0:ℝ) (1/2), reportT u=T := by
  have m : ContinuousOn reportT (Icc (0:ℝ) (1/2)) := by
    unfold reportT
    refine ContinuousOn.div ?_ ?_ ?_
    · fun_prop
    · fun_prop
    intro u h
    have p : 0<2+u-u^2 := by nlinarith [h.1,h.2]
    exact p.ne'
  apply intermediate_value_Icc (by norm_num : (0:ℝ)≤1/2) m
  constructor <;> norm_num [reportT] <;> linarith

theorem report_curve {u : ℝ} (l : 0≤u) (h : u≤1/2) :
    reportV (reportT u) (reportA u)=relayValue u := by
  have t : 0<2+u-u^2 := by nlinarith
  have p := (relay_poly l h).1
  have r := sqrt_pos.mpr p
  have q : √(1+4*(reportT u)^2) = √(relayP u)/(2+u-u^2) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),div_pow,Real.sq_sqrt p.le]
    unfold reportT
    field_simp
    unfold relayP
    ring
  unfold reportV
  rw [q]
  unfold reportA relayValue reportT
  field_simp
  unfold relayN
  ring

theorem report_descends {T a b : ℝ} (p : 0≤T) (order : b≤a) :
    reportV T a ≤ reportV T b := by
  have r : 0<√(1+4*T^2) := by positivity
  have u : √(1+4*T^2)≤1+2*T := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith⟩
  unfold reportV
  field_simp
  rw [mul_comm (T^2) 4]
  linarith only [mul_le_mul_of_nonneg_right u (sub_nonneg.mpr order)]

theorem report_small {T : ℝ} (p : 0≤T) (h : T≤1/2) :
    reportV T 0≤relayValue 0 := by
  rw [←report_curve (le_refl (0:ℝ)) (by norm_num)]
  norm_num [reportV,reportA,reportT]
  have z : 0<√(1+4*T^2) := by positivity
  have y : 0<√(2:ℝ) := by positivity
  field_simp
  rw [mul_comm (T^2) 4]
  have s : (2*T*√2)^2≤(√(1+4*T^2))^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sq_sqrt (by positivity)]
    nlinarith
  exact le_of_sq_le_sq s z.le

theorem report_exhausts {T a b : ℝ} (price : 0≤1-2*(a+b)+3*a*b)
    (sum : a+b=T) (pa : 0≤a) (pt : 0≤T) (h : T≤1) :
    ∃ u∈Icc (0:ℝ) (1/2), reportV T a≤relayValue u := by
  rcases le_total T (1/2) with e|e
  · exact ⟨0,⟨le_rfl,by norm_num⟩,(report_descends pt pa).trans (report_small pt e)⟩
  obtain ⟨u,m,eu⟩ := report_interval e (report_conflict price sum h)
  have p := m.1
  have l := m.2
  let B := (1-u)/(2-u)
  have v : 0<2-u := by linarith
  have w : 0<2+u-u^2 := by nlinarith
  have v₀ : (1+u)*reportA u=u := by unfold reportA;field_simp
  have v₁ : (2-u)*B=1-u := by unfold B;field_simp
  have v₂ : reportA u≤B := by unfold reportA B;field_simp;linarith
  have v₃ : reportA u+B=reportT u := by unfold reportA B reportT;field_simp;ring
  have rel := relay_lower price (sum.trans (v₃.trans eu).symm) v₂ (relay_sharp v₀ v₁)
  refine ⟨u,m,(report_descends pt rel).trans ?_⟩
  rw [←eu,report_curve p l]


theorem report_realized {k T a f g m : ℝ} (pk : 0≤k) (hk : k<1)
    (eig : T*(1-k^2)=k) (left : f*m = 1-(1-k)*a)
    (right : g*(1+k^2) = 3*m*k) :
    f*g/3=reportV T a := by
  have low : 0<1-k^2 := by nlinarith
  have u : T=k/(1-k^2) := (eq_div_iff low.ne').mpr eig
  have s : √(1+4*T^2)=(1+k^2)/(1-k^2) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),u]
    field_simp
    ring
  unfold reportV
  rw [s,u]
  field_simp
  linarith only [endpoint_price left right]


theorem report_all :
    ∃ v ∈ Icc ((825503754:ℝ)/10^10) (825503755/10^10),
       relayC v=0 ∧
       ∀ (T a b : ℝ), 0≤1-2*(a+b)+3*a*b → a+b=T →
       0≤a → 0≤T → T≤1 → reportV T a≤relayValue v := by
  obtain ⟨v,h,e,m⟩ := unique_report
  refine ⟨v,h,e,?_⟩
  intro T a b price sum pa pt bound
  obtain ⟨u,hu,s⟩ := report_exhausts price sum pa pt bound
  rcases eq_or_ne u v with q|q
  · rwa [←q]
  exact s.trans (m u hu q).le

theorem relay_cycle {x y z a b c t P : ℝ}
    (xn : 0≤x) (yn : 0≤y) (zn : 0≤z) (an : 0≤a) (bn : 0≤b) (cn : 0≤c)
    (ta : t≤x*b) (tb : t≤y*c) (tc : t≤z*a)
    (sa : x*a≤P) (sb : y*b≤P) (sc : z*c≤P) : t≤P := by
  have p := (mul_nonneg xn an).trans sa
  by_contra! h
  have l : 0<t := p.trans_lt h
  have v := mul_le_mul (mul_le_mul ta tb l.le (mul_nonneg xn bn)) tc l.le
    (mul_nonneg (mul_nonneg xn bn) (mul_nonneg yn cn))
  have u := mul_le_mul (mul_le_mul sa sb (mul_nonneg yn bn) p) sc (mul_nonneg zn cn) (mul_nonneg p p)
  have g : P^3<t^3 := pow_lt_pow_left₀ h p (by decide)
  linarith only [v,u,g]

end
end Suspension
