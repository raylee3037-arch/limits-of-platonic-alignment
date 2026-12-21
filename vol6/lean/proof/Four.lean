import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Sqrt
/-! Core finite identities. Predictor outputs here are divided by beta.
There is no continuity or uniform slope assumption in the equivalence. -/
namespace Stable
noncomputable section

def frame (a b c : ℝ) := a^2 + b^2 + c^2 = 1
def D (a : ℝ) : ℝ := 2 - 2 * |a|
def contrast (t x y : ℝ) := t*(x-y)/4
def excess4 (a b c t x y u v : ℝ) :=
  c^2+((x-a-t*b)^2+(y-a+t*b)^2+(u+a)^2+(v+a)^2)/4

theorem contrast_identity {t : ℝ} (ht : t^2 = 2) (a b c x y u v : ℝ) :
    excess4 a b c t x y u v = c^2 + (contrast t x y - b)^2 +
      (x+y-2*a)^2/8 + ((u+a)^2+(v+a)^2)/4 := by
  unfold excess4 contrast
  linear_combination (b^2/2-(x-y)^2/16)*ht

theorem contrast_floor {t : ℝ} (ht : t^2 = 2) (a b c x y u v : ℝ) :
    c^2+(contrast t x y - b)^2 ≤ excess4 a b c t x y u v := by
  rw [contrast_identity ht]
  linarith [sq_nonneg (x+y-2*a),sq_nonneg (u+a),sq_nonneg (v+a)]

theorem sign_bounds {a b c : ℝ} (f : frame a b c) :
    b^2+c^2 ≤ D a ∧ D a ≤ 2*(b^2+c^2) := by
  unfold frame at f
  unfold D
  have h : |a| ≤ 1 := by nlinarith [sq_abs a,sq_nonneg b,sq_nonneg c]
  constructor
  · nlinarith [sq_nonneg (1-|a|),sq_abs a]
  nlinarith [sq_abs a,abs_nonneg a]

theorem contrast_upper {a b c h d : ℝ} (f : frame a b c)
    (loss : c^2+(d-b)^2 ≤ h) : d^2 ≤ 2*h + 2*D a := by
  nlinarith [(sign_bounds f).1,sq_nonneg (d-2*b),sq_nonneg c]

theorem sign_upper {a b c h d : ℝ} (f : frame a b c)
    (loss : c^2+(d-b)^2 ≤ h) : D a ≤ 4*h + 4*d^2 := by
  nlinarith [(sign_bounds f).2,sq_nonneg (b-2*d),sq_nonneg c]

theorem exact_collision {a b c t x y u v : ℝ} (f : frame a b c)
    (ht : t^2 = 2) (functional : c=0 → x=y)
    (h : excess4 a b c t x y u v = 0) : D a = 0 := by
  have k := contrast_floor ht a b c x y u v
  rw [h] at k
  have hc : c=0 := by nlinarith [sq_nonneg (contrast t x y - b)]
  have hd : contrast t x y = 0 := by rw [contrast,functional hc,sub_self,mul_zero,zero_div]
  nlinarith [(sign_bounds f).1, sign_upper f k, sq_nonneg b, sq_nonneg c]

theorem affine_shape {a b c : ℝ} (f : frame a b c) :
    -(1+a^2) ≤ 2*(a^2+b*c) ∧ 2*(a^2+b*c) ≤ 1+a^2 := by
  unfold frame at f
  constructor
  · nlinarith [sq_nonneg (b+c),sq_nonneg a]
  nlinarith [sq_nonneg (b-c)]

theorem affine_readout {a b c t : ℝ} (f : frame a b c) (ht : t^2 = 2)
    (p r : ℝ) :
    excess4 a b c t (p*(a+t*c)+r) (p*(a-t*c)+r) (p*(-a+t*b)+r) (p*(-a-t*b)+r) =
      1-(a^2+b*c)^2 + (p-(a^2+b*c))^2+r^2 := by
  unfold frame at f
  unfold excess4
  linear_combination (p^2+1)*f + ((p*c-b)^2+(p*b)^2)/2*ht

theorem affine_sharp {a b c h : ℝ} (f : frame a b c)
    (loss : 1-(a^2+b*c)^2 ≤ h) : 4*(1-h) ≤ (1+a^2)^2 := by
  obtain ⟨u,v⟩ := affine_shape f
  nlinarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)]

theorem affine_rate {a b c h : ℝ} (f : frame a b c)
    (loss : 1-(a^2+b*c)^2 ≤ h) : 3*D a ≤ 8*h := by
  have hh := affine_sharp f loss
  have hs := (sign_bounds f).2
  unfold frame at f
  nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ 1-a^2 by
    nlinarith [sq_nonneg b,sq_nonneg c])]

theorem tangent_conflict {a b c h d r : ℝ} (f : frame a b c)
    (loss : c^2+(d-b)^2 ≤ h) (sec : d^2 ≤ r^2*c^2) :
    D a ≤ 4*h*(1+r^2) := by
  have le : c^2 ≤ h := by linarith [sq_nonneg (d-b)]
  nlinarith [sign_upper f loss,mul_le_mul_of_nonneg_left le (sq_nonneg r)]

def fades {X : Type} (h b : X → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x, h x < δ → b x < ε

theorem contrast_stable {X : Type} (a b c h d : X → ℝ)
    (f : ∀ x, frame (a x) (b x) (c x))
    (loss : ∀ x, (c x)^2+(d x-b x)^2 ≤ h x) :
    fades h (fun x => D (a x)) ↔ fades h (fun x => (d x)^2) := by
  constructor
  · intro s ε he
    obtain ⟨δ,hδ,k⟩ := s (ε/4) (by linarith)
    refine ⟨min δ (ε/4),lt_min hδ (by linarith),fun x hx => ?_⟩
    obtain ⟨l,r⟩ := lt_min_iff.mp hx
    have g : D (a x) < ε / 4 := k _ l
    linarith [contrast_upper (f x) (loss x)]
  intro s ε he
  obtain ⟨δ,hδ,k⟩ := s (ε/8) (by linarith)
  refine ⟨min δ (ε/8),lt_min hδ (by linarith),fun x hx => ?_⟩
  obtain ⟨l,r⟩ := lt_min_iff.mp hx
  have g : (d x)^2 < ε / 8 := k _ l
  linarith [sign_upper (f x) (loss x)]

end
end Stable
