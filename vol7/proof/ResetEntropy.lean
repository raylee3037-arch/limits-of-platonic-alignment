import HiddenEntropy
import ResetPrice
import Mathlib.Tactic.FieldSimp

/-! A four-value posterior. The underlying actuator can have any
number of private states. It suffices that the retained state and
published cell determine both bits. -/
namespace Suspension
noncomputable section
open Real Finset
variable {a b c d : ℝ}

def inkNats (a : ℝ) := -a*log a

theorem split_ink (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) :
    inkNats (a+b)+4*a*b*log 2 ≤ inkNats a+inkNats b := by
  rcases ha.eq_or_lt with e|i
  · simp [← e,inkNats]
  rcases hb.eq_or_lt with e|j
  · simp [← e,inkNats]
  have s := add_pos i j
  have u : a/(a+b) ≤ 1 := (div_le_one s).mpr (by linarith)
  have v : 1-a/(a+b)=b/(a+b) := by field_simp;ring
  have bound := entropy_quadratic (a/(a+b)) (div_nonneg ha s.le) u
  have id : (a+b)*binEntropy (a/(a+b))=inkNats a+inkNats b-inkNats (a+b) := by
    simp only [binEntropy,log_inv,v,log_div i.ne' s.ne',log_div j.ne' s.ne',inkNats]
    field_simp
    ring
  have t := mul_le_mul_of_nonneg_left bound s.le
  rw [id,v] at t
  have ex : (a+b)*(4*(a/(a+b))*(b/(a+b))*log 2)=4*a*b*log 2/(a+b) := by
    field_simp
  have w : 0 ≤ 4*a*b*log 2 := by positivity
  have z : 4*a*b*log 2 ≤ 4*a*b*log 2/(a+b) :=
    (le_div_iff₀ s).mpr (by nlinarith)
  rw [ex] at t
  linarith

def fourInk (a b c d : ℝ) := (inkNats a+inkNats b+inkNats c+inkNats d)/log 2
def shadeOne (a b c d : ℝ) := 4*(a+b)*(c+d)

theorem four_ink (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (s : a+b+c+d=1) :
    shadeOne a b c d + 4*a*b + 4*c*d ≤ fourInk a b c d := by
  have h := split_ink (add_nonneg ha hb) (add_nonneg hc hd) (by linarith)
  rw [show a+b+(c+d)=1 from by linarith, show inkNats 1=0 by simp [inkNats]] at h
  have j := split_ink ha hb (by linarith)
  have k := split_ink hc hd (by linarith)
  unfold fourInk shadeOne
  apply (le_div_iff₀ (show 0 < log 2 by positivity)).mpr
  linarith

theorem cell_shades (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (s : a+b+c+d=1) :
    shadeOne a b c d ≤ fourInk a b c d ∧
    shadeOne a c b d ≤ fourInk a b c d ∧
    shadeOne a b c d+shadeOne a c b d+shadeOne a d b c ≤ 2*fourInk a b c d := by
  have j := four_ink ha hb hc hd s
  have k := four_ink ha hc hb hd (by linarith)
  rw [show fourInk a c b d=fourInk a b c d by unfold fourInk;ring] at k
  refine ⟨by linarith [mul_nonneg ha hb,mul_nonneg hc hd],
    by linarith [mul_nonneg ha hc,mul_nonneg hb hd],?_⟩
  unfold shadeOne at *
  linarith

variable {R : Type} [Fintype R]
def meanShade (p a b c d : R → ℝ) := ∑ i,p i*shadeOne (a i) (b i) (c i) (d i)

theorem reset_from_cells {p a b c d : R → ℝ} {h r s t : ℝ}
    (np : ∀ i,0≤p i) (na : ∀ i,0≤a i) (nb : ∀ i,0≤b i)
    (nc : ∀ i,0≤c i) (nd : ∀ i,0≤d i)
    (mass : ∀ i,a i+b i+c i+d i=1)
    (bill : (∑ i,p i*fourInk (a i) (b i) (c i) (d i)) ≤ h)
    (rp : 0≤r) (sp : 0≤s) (rq : r≤1) (sq : s≤1)
    (cx : (3/4)*(1-r)*(1-meanShade p a b c d) ≤ 3/8)
    (cy : (3/4)*(1-s)*(1-meanShade p a c b d) ≤ 3/8)
    (cz : (9/16)*(1-r-s)*(1-meanShade p a d b c) ≤ 3/8)
    (tp : 0≤t) :
    resetBill t ≤ h+t*(r+s) := by
  have cells i := cell_shades (na i) (nb i) (nc i) (nd i) (mass i)
  have u : meanShade p a b c d ≤ h :=
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (cells i).1 (np i)).trans bill
  have v : meanShade p a c b d ≤ h :=
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (cells i).2.1 (np i)).trans bill
  have h0 : 0≤h := by
    apply le_trans _ u
    unfold meanShade shadeOne
    exact sum_nonneg fun i _ => mul_nonneg (np i) (mul_nonneg
      (mul_nonneg (by norm_num) (add_nonneg (na i) (nb i))) (add_nonneg (nc i) (nd i)))
  have w := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (cells i).2.2 (np i)
  simp only [mul_add,sum_add_distrib] at w
  have ex (i) : p i*(2*fourInk (a i) (b i) (c i) (d i))=
      2*(p i*fourInk (a i) (b i) (c i) (d i)) := by ring
  simp_rw [ex,←mul_sum] at w
  apply joint_reset_price (u:=meanShade p a b c d) (v:=meanShade p a c b d)
    (w:=meanShade p a d b c) _ tp
  refine ⟨rp,sp,rq,sq,h0,u,v,?_,by linarith,by linarith,by linarith⟩
  unfold meanShade
  linarith

end
end Suspension
