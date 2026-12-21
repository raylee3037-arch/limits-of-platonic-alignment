import TupleBound
import Mathlib.Algebra.Order.Field.Basic
/-! The residual of arbitrary randomized releases dominates the product
bound. For each probe leaf select a single posterior minimizing the
sum for that leaf. This selection is used only to prove the lower bound. -/
namespace Suspension
noncomputable section
open Finset
open scoped Classical
variable {G Y : Type} [Fintype G] [Fintype Y] {d r p : ℕ}

structure ProbePost (q : G → Y → Bits d → ℝ) (w : G → Y → ℝ) (r : ℕ) : Prop where
  nn : ∀ g y x, 0≤q g y x
  total : ∀ g y, ∑ x, q g y x=1
  few : ∀ g y, Few (q g y) (2^r)
  pos : ∀ g y, 0≤w g y
  mix : ∀ g, ∑ y, w g y=1

def settingLoss (c : Bits d → G) (q : G → Y → Bits d → ℝ) (w : G → Y → ℝ)
    (m : Bits d) := ∑ y, w (c m) y * (signal (q (c m) y) m)^2

def totalResidual (c : Bits d → G) (q : G → Y → Bits d → ℝ) (w : G → Y → ℝ) :=
    ∑ m ∈ univ.erase (flatWord d), settingLoss c q w m

variable {q : G → Y → Bits d → ℝ} {w : G → Y → ℝ}

omit [Fintype G] in
theorem settings_full (v : ProbePost q w r) (c : Bits d → G) :
    (∑ m, settingLoss c q w m)=1+totalResidual c q w := by
  have e : settingLoss c q w (flatWord d)=1 := by
    simp only [settingLoss,flat_signal (v.total _ _),one_pow,mul_one,v.mix]
  unfold totalResidual
  rw [← add_sum_erase univ _ (mem_univ (flatWord d)),e]

theorem replace_leaf [Nonempty Y] (v : ProbePost q w r) (c : Bits d → G) :
    ∃ f : G → Y, (∑ m, signal (q (c m) (f (c m))) m^2) ≤ ∑ m, settingLoss c q w m := by
  let S (g) := univ.filter fun m => c m=g
  let F (g : G) (y : Y) := ∑ m ∈ S g, signal (q g y) m^2
  choose f _ h using fun g => exists_min_image univ (F g) univ_nonempty
  have a (g) : F g (f g)≤∑ m ∈ S g, settingLoss c q w m := by
    have e : (∑ m ∈ S g, settingLoss c q w m)=∑ y, w g y*F g y := by
      simp only [F,mul_sum]
      rw [sum_comm (s:=univ) (t:=S g)]
      refine sum_congr rfl ?_
      intro m t
      simp only [settingLoss,(mem_filter.mp t).2]
    rw [e]
    have s := sum_le_sum (s:=univ) fun y hy =>
      mul_le_mul_of_nonneg_left (h g y hy) (v.pos g y)
    rwa [←sum_mul,v.mix,one_mul] at s
  have decomp (H : Bits d → ℝ) : (∑ g, ∑ m ∈ S g, H m)=∑ m, H m := by
    simp only [S,sum_filter]
    rw [sum_comm]
    simp
  refine ⟨f,?_⟩
  rw [←decomp,←decomp (settingLoss c q w)]
  apply sum_le_sum
  intro g _
  apply le_trans _ (a g)
  apply le_of_eq
  apply sum_congr rfl
  intro m hm
  rw [(mem_filter.mp hm).2]

theorem probe_floor [Nonempty Y] (v : ProbePost q w r) (c : Bits d → G) :
    (2:ℝ)^d≤2^(r*Fintype.card G)*(1+totalResidual c q w) := by
  obtain ⟨f,hf⟩ := replace_leaf v c
  have h := tuple_collision (p:=fun g => q g (f g)) (fun g => v.nn _ _)
    (fun g => v.total _ _) (fun g => v.few _ _) c
  rw [← settings_full v, pow_mul]
  push_cast at h
  exact h.trans (mul_le_mul_of_nonneg_left hf (by positivity))

theorem residual_zero_width [Nonempty Y] (v : ProbePost q w r) (c : Bits d → G)
    (silent : totalResidual c q w=0) (capacity : Fintype.card G≤2^p) :
    d≤r*2^p := by
  have h := probe_floor v c
  rw [silent,add_zero,mul_one] at h
  exact le_trans ((pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp h)
    (Nat.mul_le_mul_left _ capacity)
end
end Suspension
