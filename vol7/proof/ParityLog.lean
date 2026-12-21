import BlockCover
import ActiveLaw

/-! Derive a single learner law on all settings and positive tags, with
no branchwise reset of the optimizer or its orthogonal map. -/
namespace Suspension
noncomputable section
open Finset Align Approx Platonic
open scoped Classical
variable {G Y : Type} [Fintype Y] {d r : ℕ}

def UniformWord (q : G → Y → Bits d → ℝ) (w : G → Y → ℝ) :=
  ∀ g x, ∑ y, w g y * q g y x=((2:ℝ)^d)⁻¹

theorem uniform_bits (H : G → Finset (Fin d)) :
    UniformWord (fun g => cubeLaw (H g)) (fun g => tagLawBits (H g)) := by
  intro g x
  simp [release_bayes]

theorem contrast_center {m : Bits d} (active : m≠flatWord d) :
    (∑ x, contrast m x)=0 := by
  have v : ∃ i, m i=true := by
    by_contra! a
    exact active (funext fun i => by simpa [flatWord] using a i)
  obtain ⟨i,hi⟩ := v
  unfold contrast
  rw [←Fintype.prod_sum (fun j x => signAt (m j) x)]
  apply prod_eq_zero (mem_univ i)
  norm_num [signAt,hi]

def modeSet (d : ℕ) := univ.erase (flatWord d)
abbrev Readouts (c : Bits d → G) (w : G → Y → ℝ) :=
  {z : Bits d × Y // z.1∈modeSet d ∧ 0<w (c z.1) z.2}
def settingPrice (c : Bits d → G) (w : G → Y → ℝ) (z : Readouts c w) :=
    w (c z.1.1) z.1.2 / (modeSet d).card
def settingShift (c : Bits d → G) (q : G → Y → Bits d → ℝ)
    (w : G → Y → ℝ) (z : Readouts c w) := signal (q (c z.1.1) z.1.2) z.1.1

variable {c : Bits d → G} {q : G → Y → Bits d → ℝ} {w : G → Y → ℝ}

theorem mode_count (d : ℕ) : (modeSet d).card=2^d-1 := by
  rw [modeSet,card_erase_of_mem (mem_univ _),card_univ,bits_count]

theorem mode_mass (hd : 0<d) : (0:ℝ)<(modeSet d).card := by
  have h : 1<(2:ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
  exact_mod_cast (by rw [mode_count];omega : 0<(modeSet d).card)

omit [Fintype Y] in
theorem setting_pos (hd : 0<d) (z : Readouts c w) :
    0<settingPrice c w z := div_pos z.2.2 (mode_mass hd)

theorem read_expect (v : ProbePost q w r) (c : Bits d → G) (f : Bits d → Y → ℝ) :
    (∑ z : Readouts c w, settingPrice c w z * f z.1.1 z.1.2) =
    (∑ m ∈ modeSet d, ∑ y, w (c m) y * f m y) / (modeSet d).card := by
  let S := (modeSet d) ×ˢ (univ : Finset Y)
  let t := fun z : Bits d × Y => w (c z.1) z.2*f z.1 z.2
  let U := S.filter fun z => 0<w (c z.1) z.2
  have a : (∑ z ∈ U, t z)=∑ z : Readouts c w, t z.val := sum_subtype _ (by simp [U,S]) t
  have b : (∑ z ∈ U, t z)=∑ z ∈ S, t z := by
    apply sum_subset (filter_subset _ _)
    intro z hz e
    have l : w (c z.1) z.2=0 :=
      le_antisymm (le_of_not_gt fun u => e (mem_filter.mpr ⟨hz,u⟩)) (v.pos _ _)
    simp [t,l]
  have h (z : Readouts c w) :
      settingPrice c w z*f z.val.1 z.val.2=t z.val*(↑(modeSet d).card:ℝ)⁻¹ := by
    unfold settingPrice t
    ring
  simp only [h,←sum_mul,←a,b]
  rw [div_eq_mul_inv]
  unfold S
  rw [sum_product]

theorem read_total (hd : 0<d) (v : ProbePost q w r) (c : Bits d → G) :
    ∑ z, settingPrice c w z=1 := by
  have h := read_expect v c (fun _ _ => 1)
  simpa [v.mix,(mode_mass hd).ne'] using h

theorem read_center (v : ProbePost q w r) (u : UniformWord q w) (c : Bits d → G) :
    wt (settingPrice c w) (settingShift c q w)=0 := by
  unfold wt settingShift
  rw [read_expect v c (fun m y => signal (q (c m) y) m)]
  have t (m) (hm : m∈modeSet d) :
      (∑ y, w (c m) y*signal (q (c m) y) m)=0 := by
    simp only [signal,mul_sum,←mul_assoc]
    rw [sum_comm]
    simp only [←sum_mul,u _ _,←mul_sum,contrast_center (mem_erase.mp hm).1,mul_zero]
  rw [sum_eq_zero t,zero_div]

theorem read_charge (v : ProbePost q w r) (c : Bits d → G) :
    curvature (settingPrice c w) (settingShift c q w)=
      totalResidual c q w / (modeSet d).card := by
  rw [curvature_value]
  exact read_expect v c (fun m y => (signal (q (c m) y) m)^2)

end
end Suspension
