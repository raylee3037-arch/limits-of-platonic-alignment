import Closure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Sensitivity of an infimum. Parameters have no topology, the infimum
need not be attained and the observed scalar may come from deployment. -/
namespace Stable
noncomputable section
open Set
variable {X : Type}

structure Envelope (e b : X → ℝ) (v : ℝ → ℝ) : Prop where
  nn : ∀ x, 0 ≤ e x
  low : ∀ δ : ℝ, 0 < δ → ∃ x, e x < δ
  bounded : ∃ B : ℝ, 0 < B ∧ ∀ x, |b x| ≤ B
  lower : ∀ s x, v s ≤ e x + s * b x
  approx : ∀ s δ : ℝ, 0 < δ → ∃ x, e x + s * b x < v s + δ

variable {e b : X → ℝ} {v : ℝ → ℝ}

def value (e b : X → ℝ) (s : ℝ) := sInf (Set.range (fun x => e x + s*b x))

theorem value_envelope (nn : ∀ x, 0 ≤ e x)
    (low : ∀ δ : ℝ, 0 < δ → ∃ x, e x < δ)
    (bounded : ∃ B : ℝ, 0 < B ∧ ∀ x, |b x| ≤ B) :
    Envelope e b (value e b) := by
  have bd (s : ℝ) : BddBelow (Set.range (fun x => e x+s*b x)) := by
    obtain ⟨B,_,h⟩ := bounded
    refine ⟨-(|s| * B),?_⟩
    rintro _ ⟨x,rfl⟩
    have a := mul_le_mul_of_nonneg_left (h x) (abs_nonneg s)
    rw [← abs_mul] at a
    exact (abs_le.mp a).1.trans (le_add_of_nonneg_left (nn x))
  refine ⟨nn,low,bounded,fun s x => csInf_le (bd s) ⟨x,rfl⟩,?_⟩
  intro s δ hd
  obtain ⟨a,_⟩ := low 1 zero_lt_one
  have ne : (Set.range (fun x => e x+s*b x)).Nonempty := ⟨_,a,rfl⟩
  obtain ⟨_,⟨x,rfl⟩,k⟩ := exists_lt_of_csInf_lt ne
    (show value e b s < value e b s + δ by linarith)
  exact ⟨x,k⟩

theorem envelope_inf (env : Envelope e b v) (s y : ℝ)
    (h : ∀ x, y ≤ e x+s*b x) : y ≤ v s := by
  by_contra! c
  obtain ⟨x,k⟩ := env.approx s _ (sub_pos.mpr c)
  linarith [h x]

theorem envelope_zero (env : Envelope e b v) : v 0 = 0 := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨x,l⟩ := env.low _ h
    linarith [env.lower 0 x]
  exact envelope_inf env _ _ (fun x => by simpa using env.nn x)

def slopeAtZero (v : ℝ → ℝ) (c : ℝ) :=
  v 0 = 0 ∧ ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, |s| < r →
    |v s - s*c| ≤ ε*|s|

def nearValue (e b : X → ℝ) (c : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x, e x < δ → |b x-c| < ε

theorem squeeze (env : Envelope e b v) {t δ : ℝ} (p : 0 < t)
    {x : X} (hx : e x ≤ δ) :
    (v t-δ)/t ≤ b x ∧ b x ≤ (δ-v (-t))/t := by
  rw [div_le_iff₀ p,le_div_iff₀ p]
  constructor <;> nlinarith [env.lower t x,env.lower (-t) x]

theorem response_witness (env : Envelope e b v) (unit : ∀ x, 0 ≤ b x ∧ b x ≤ 1)
    {t δ : ℝ} (p : 0 < t) (q : 0 < δ) :
    ∃ x y, e x < t+δ ∧ e y < t+δ ∧
      -(v t + v (-t))/t - 2*δ/t < b y - b x := by
  have u : v t ≤ t := by
    by_contra! ck
    obtain ⟨z,l⟩ := env.low _ (sub_pos.mpr ck)
    nlinarith [env.lower t z,(unit z).2]
  have w : v (-t) ≤ 0 := by
    by_contra! ck
    obtain ⟨z,l⟩ := env.low _ ck
    nlinarith [env.lower (-t) z,(unit z).1]
  obtain ⟨x,hx⟩ := env.approx t δ q
  obtain ⟨y,hy⟩ := env.approx (-t) δ q
  refine ⟨x,y,?_,?_,?_⟩
  · nlinarith [(unit x).1]
  · nlinarith [(unit y).2]
  rw [← sub_div,div_lt_iff₀ p]
  nlinarith [env.nn x,env.nn y]

theorem slope_forces (env : Envelope e b v) {c : ℝ} (h : slopeAtZero v c) :
    nearValue e b c := by
  intro ε he
  obtain ⟨r,rp,both⟩ := h.2 _ (half_pos he)
  obtain ⟨t,tp,tr⟩ := exists_between rp
  have u := (abs_le.mp (both t (by rwa [abs_of_pos tp]))).1
  have w := (abs_le.mp (both (-t) (by rwa [abs_neg,abs_of_pos tp]))).1
  rw [abs_of_pos tp] at u
  rw [abs_neg,abs_of_pos tp] at w
  refine ⟨ε/2*t,mul_pos (half_pos he) tp,fun x hx => ?_⟩
  rw [abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_right _ tp.le
    nlinarith [env.lower t x]
  apply lt_of_mul_lt_mul_right _ tp.le
  nlinarith [env.lower (-t) x]

theorem near_forces (env : Envelope e b v) {c : ℝ} (h : nearValue e b c) :
    slopeAtZero v c := by
  refine ⟨envelope_zero env,?_⟩
  intro ε he
  obtain ⟨δ,p,k⟩ := h ε he
  obtain ⟨B,bp,hb⟩ := env.bounded
  have P : 0 < B+|c| := add_pos_of_pos_of_nonneg bp (abs_nonneg _)
  refine ⟨δ/(B+|c|),div_pos p P,?_⟩
  intro s hs
  have bd (x : X) (hx : e x < δ) : |s*b x-s*c| ≤ ε*|s| := by
    rw [← mul_sub,abs_mul,mul_comm ε]
    exact mul_le_mul_of_nonneg_left (k x hx).le (abs_nonneg _)
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le]
    apply envelope_inf env
    intro x
    rcases lt_or_ge (e x) δ with h1|h1
    · linarith [(abs_le.mp (bd x h1)).1,env.nn x]
    have sm := (lt_div_iff₀ P).mp hs
    have l := (abs_le.mp (mul_le_mul_of_nonneg_left (hb x) (abs_nonneg s) |>
      fun z => (abs_mul s (b x)).le.trans z)).1
    have z := le_abs_self (s*c)
    rw [abs_mul] at z
    nlinarith [mul_nonneg he.le (abs_nonneg s)]
  by_contra! h1
  obtain ⟨x,hx⟩ := env.low _ (lt_min p (sub_pos.mpr h1))
  obtain ⟨a,d⟩ := lt_min_iff.mp hx
  linarith [(abs_le.mp (bd x a)).2,env.lower s x]

theorem response_iff (env : Envelope e b v) (c : ℝ) :
    slopeAtZero v c ↔ nearValue e b c := ⟨slope_forces env,near_forces env⟩

end
end Stable
