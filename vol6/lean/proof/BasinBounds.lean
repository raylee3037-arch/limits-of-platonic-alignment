import Escape
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! Elementary bounds for the discrete escape proof. The normalized variables
are s=1/q, A=a/s³, C=c/s, E=(b-C)/s². -/
namespace Stable
noncomputable section

structure Scaled where
  s : ℝ
  A : ℝ
  C : ℝ
  b : ℝ
  E : ℝ
  l : ℝ

structure Basin (x : Scaled) : Prop where
  pos : 0 < x.s
  slow : x.s ≤ 0.2
  along : |x.A| ≤ 3
  radial : 0.97 ≤ x.b
  top : x.b ≤ 1
  first : 0.5 ≤ x.E
  last : x.E ≤ 1.5
  aux : |x.l| ≤ x.s
  sphere : (x.s^3*x.A)^2+x.b^2+(x.s*x.C)^2 = 1
  link : x.C = x.b - x.s^2*x.E

def gainK (x : Scaled) := 1 / (100*(1+x.s^2))
def changeQ (x : Scaled) := 2*x.C*x.E - (1-x.s)*x.s^2*x.A^2
def changeC (x : Scaled) := 2*(x.C - x.E*(1+x.s^2*x.C/x.b))
def changeA (x : Scaled) := (1-x.s)^2+x.s^2-2*x.s^4*x.E/x.b
def shrinkA (x : Scaled) := 1-gainK x*changeA x
def growthQ (x : Scaled) := 1+gainK x*x.s^6*changeQ x
def rawC (x : Scaled) := x.C-gainK x*x.s^2*changeC x
def newRad (x : Scaled) :=
  Real.sqrt (1-(x.s^3*x.A*shrinkA x)^2-(x.s*rawC x)^2)

theorem cover_product {a b m n : ℝ} (h : |a| ≤ m) (k : |b| ≤ n) :
    |a*b| ≤ m*n := by
  rw [abs_mul]
  exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

variable {x : Scaled}

theorem s2 (h : Basin x) : x.s^2 ≤ 0.04 := by
  nlinarith [h.slow,h.pos]

theorem s4 (h : Basin x) : x.s^4 ≤ 0.0016 := by
  have p := pow_le_pow_left₀ h.pos.le h.slow 4
  norm_num at p ⊢
  exact p

theorem s6 (h : Basin x) : x.s^6 ≤ 0.000064 := by
  have p := pow_le_pow_left₀ h.pos.le h.slow 6
  norm_num at p ⊢
  exact p

theorem oldC_bounds (h : Basin x) : 0.91 ≤ x.C ∧ x.C ≤ 1 := by
  have l := mul_nonneg (sq_nonneg x.s) (by linarith [h.first] : 0 ≤ x.E)
  have u := mul_le_mul (s2 h) h.last (by linarith [h.first]) (by norm_num)
  rw [h.link]
  constructor <;> linarith [h.radial,h.top]

theorem gainK_bounds (h : Basin x) : 0.009 ≤ gainK x ∧ gainK x ≤ 0.01 := by
  unfold gainK
  have d : 0 < 100*(1+x.s^2) := by positivity
  rw [le_div_iff₀ d, div_le_iff₀ d]
  constructor <;> linarith [s2 h,sq_nonneg x.s]

theorem changeQ_bounds (h : Basin x) : 0.5 ≤ changeQ x ∧ changeQ x ≤ 3 := by
  obtain ⟨cl,cr⟩ := oldC_bounds h
  have ce := mul_le_mul cl h.first (by norm_num) (by linarith)
  have ce' := mul_le_mul cr h.last (by linarith [h.first]) (by norm_num)
  have p : 0 ≤ (1-x.s)*x.s^2*x.A^2 :=
    mul_nonneg (mul_nonneg (by linarith [h.slow]) (sq_nonneg _)) (sq_nonneg _)
  have u : (1-x.s)*x.s^2*x.A^2 ≤ 0.36 := by
    have v : (1-x.s)*x.s^2 ≤ 1*0.04 :=
      mul_le_mul (by linarith [h.pos]) (s2 h) (sq_nonneg _) zero_le_one
    have aa : x.A^2 ≤ 9 := by nlinarith [h.along,sq_abs x.A,abs_nonneg x.A]
    linarith [mul_le_mul v aa (sq_nonneg _) (by norm_num)]
  unfold changeQ
  constructor <;> linarith

theorem adjust_bounds (h : Basin x) : 0 ≤ x.s^2*x.C/x.b ∧ x.s^2*x.C/x.b ≤ 0.05 := by
  obtain ⟨cl,cr⟩ := oldC_bounds h
  have b0 : 0 < x.b := by linarith [h.radial]
  constructor
  · exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) b0.le
  rw [div_le_iff₀ b0]
  linarith [h.radial,mul_le_mul (s2 h) cr (by linarith) (by norm_num)]

theorem changeC_bounds (h : Basin x) : |changeC x| ≤ 1.4 := by
  obtain ⟨cl,cr⟩ := oldC_bounds h
  obtain ⟨l,u⟩ := adjust_bounds h
  have p : x.E*(1+x.s^2*x.C/x.b) ≤ 1.5*1.05 :=
    mul_le_mul h.last (by linarith) (by linarith) (by norm_num)
  have a : 0.5*1 ≤ x.E*(1+x.s^2*x.C/x.b) :=
    mul_le_mul h.first (by linarith) (by norm_num) (by linarith [h.first])
  rw [changeC,abs_le]
  constructor <;> linarith

theorem changeA_bounds (h : Basin x) : 0.5 ≤ changeA x ∧ changeA x ≤ 1 := by
  have b0 : 0 < x.b := by linarith [h.radial]
  have n := mul_le_mul (s4 h) h.last (by linarith [h.first]) (by norm_num)
  have p : 2*x.s^4*x.E/x.b ≤ 0.01 := by
    rw [div_le_iff₀ b0]
    linarith [h.radial]
  have a : 0 ≤ 2*x.s^4*x.E/x.b :=
    div_nonneg (mul_nonneg (by positivity) (by linarith [h.first])) b0.le
  unfold changeA
  constructor <;> nlinarith [h.slow,h.pos]

theorem shrinkA_bounds (h : Basin x) : 0.99 ≤ shrinkA x ∧ shrinkA x ≤ 0.996 := by
  obtain ⟨l,u⟩ := changeA_bounds h
  obtain ⟨v,w⟩ := gainK_bounds h
  have a := mul_le_mul v l (by norm_num) (by linarith)
  have b := mul_le_mul w u (by linarith) (by norm_num)
  unfold shrinkA
  constructor <;> linarith

theorem growth_step (h : Basin x) :
    0.0045*x.s^6 ≤ growthQ x-1 ∧ growthQ x-1 ≤ 0.03*x.s^6 := by
  obtain ⟨l,u⟩ := changeQ_bounds h
  obtain ⟨v,w⟩ := gainK_bounds h
  have a := mul_le_mul v l (by norm_num) (by linarith)
  have b := mul_le_mul w u (by linarith) (by norm_num)
  unfold growthQ
  constructor <;> linarith [mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ x.s^6),
    mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ x.s^6)]

theorem growthQ_bounds (h : Basin x) : 1 ≤ growthQ x ∧ growthQ x ≤ 1.000002 := by
  obtain ⟨l,u⟩ := growth_step h
  constructor <;> linarith [s6 h,show 0 ≤ x.s^6 by positivity]

theorem rawC_diff (h : Basin x) : |rawC x-x.C| ≤ 0.00056 := by
  obtain ⟨l,u⟩ := gainK_bounds h
  rw [rawC,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,
    abs_of_nonneg (mul_nonneg (by linarith : 0 ≤ gainK x) (sq_nonneg x.s))]
  have k := mul_le_mul u (s2 h) (sq_nonneg _) (by norm_num)
  linarith [mul_le_mul k (changeC_bounds h) (abs_nonneg _) (by norm_num)]

theorem rawC_bounds (h : Basin x) : 0.9 ≤ rawC x ∧ rawC x ≤ 1.001 := by
  obtain ⟨l,u⟩ := abs_le.mp (rawC_diff h)
  obtain ⟨a,b⟩ := oldC_bounds h
  constructor <;> linarith

end
end Stable
