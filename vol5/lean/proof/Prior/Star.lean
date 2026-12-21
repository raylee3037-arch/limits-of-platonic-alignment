import Anchor
import TwoViews

/-! All views are compared to a single world frame. The target may be
prescribed, or may range over all centered white functions on the world. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
variable {S X Y : Type} [Fintype S] {p : S → ℝ} {m : ℕ}

def targetFloor (p : S → ℝ) (x : S → X) (h : S → Vec m) : ℝ :=
  2 * m - 2 * support p x (cols p h)

theorem target_lower (hp : ∀ s, 0 < p s) (x : S → X) {h : S → Vec m} (hh : White p h)
    {f : X → Vec m} (hf : White p (f ∘ x)) (Q : Rotation m) :
    targetFloor p x h ≤ err p h (Q ∘ (f ∘ x)) := by
  have hq : White p ((Q ∘ f) ∘ x) := white_rotate hf Q
  change _ ≤ err p h ((Q ∘ f) ∘ x)
  rw [err_eq hp hh hq]
  have e := score_bound hp x (cols p h) hq
  unfold score at e
  unfold targetFloor
  linarith only [e]

theorem target_attain (hp : ∀ s, 0 < p s) {x : S → X} {h : S → Vec m} (hh : White p h)
    (hd : m ≤ finrank ℝ (view p x)) :
    ∃ f : X → Vec m, White p (f ∘ x) ∧ err p h (f ∘ x) = targetFloor p x h := by
  obtain ⟨f,hf,hf'⟩ := score_attain hp (cols p h) hd
  refine ⟨f,hf,?_⟩
  rw [err_eq hp hh hf]
  unfold targetFloor
  rw [← hf']
  rfl

theorem target_iff (hp : ∀ s, 0 < p s) (x : S → X) {h : S → Vec m} (hh : White p h)
    (b : ℝ) :
    (∃ (f : X → Vec m) (Q : Rotation m), White p (f ∘ x) ∧ err p h (Q ∘ (f ∘ x)) ≤ b) ↔
    m ≤ finrank ℝ (view p x) ∧ targetFloor p x h ≤ b := by
  constructor
  · rintro ⟨f,Q,hf,e⟩
    exact ⟨(local_dimension hp x).mp ⟨f,hf⟩,(target_lower hp x hh hf Q).trans e⟩
  · rintro ⟨hd,he⟩
    obtain ⟨f,hf,e⟩ := target_attain hp hh hd
    exact ⟨f,LinearIsometryEquiv.refl ℝ _,hf,e.le.trans he⟩

variable {I : Type} {V : I → Type}

def Fits (p : S → ℝ) (v : ∀ i, S → V i) (m : ℕ) : Prop :=
  ∀ i, m ≤ finrank ℝ (view p (v i))

/-- One fixed orthogonal map per modality. Budgets may differ. -/
def StarOK (p : S → ℝ) (v : ∀ i, S → V i) (m : ℕ) (b : I → ℝ) : Prop :=
  ∃ h : S → Vec m, White p h ∧ ∀ i, ∃ (f : V i → Vec m) (Q : Rotation m),
    White p (f ∘ v i) ∧ err p h (Q ∘ (f ∘ v i)) ≤ b i

theorem star_iff (hp : ∀ s, 0 < p s) (v : ∀ i, S → V i) (m : ℕ) (b : I → ℝ) :
    StarOK p v m b ↔ Fits p v m ∧
      ∃ h : S → Vec m, White p h ∧ ∀ i, targetFloor p (v i) h ≤ b i := by
  constructor
  · rintro ⟨h,hh,H⟩
    have t (i : I) := (target_iff hp (v i) hh (b i)).mp (H i)
    exact ⟨fun i => (t i).1,h,hh,fun i => (t i).2⟩
  · rintro ⟨hd,h,hh,H⟩
    exact ⟨h,hh,fun i => (target_iff hp (v i) hh _).mpr ⟨hd i,H i⟩⟩

theorem zero_star (hp : ∀ s, 0 < p s) (v : ∀ i, S → V i) (m : ℕ) :
    StarOK p v m (fun _ => 0) ↔ Joint p v m := by
  constructor
  · rintro ⟨h,hh,H⟩
    refine ⟨h,hh,fun i => ?_⟩
    obtain ⟨f,Q,_,e⟩ := H i
    exact ⟨f,Q,(err_zero_iff hp).mp e⟩
  · rintro ⟨h,hh,H⟩
    refine ⟨h,hh,fun i => ?_⟩
    obtain ⟨f,Q,e⟩ := H i
    have ea : h = (Q ∘ f) ∘ v i := funext e
    exact ⟨Q ∘ f,LinearIsometryEquiv.refl ℝ _,ea ▸ hh,(err_zero_iff hp).mpr e⟩

theorem star_components [Nonempty S] (hp : ∀ s, 0 < p s) (v : ∀ i, S → V i) (m : ℕ) :
    (Fits p v m ∧ ∃ h : S → Vec m, White p h ∧ ∀ i, targetFloor p (v i) h ≤ 0) ↔
      m + 1 ≤ Nat.card (Quotient (partition v)) := by
  rw [← joint_iff hp,← zero_star hp,star_iff hp]

variable [Fintype I]

def StarSumOK (p : S → ℝ) (v : ∀ i, S → V i) (m : ℕ) (b : ℝ) : Prop :=
  ∃ (h : S → Vec m) (f : ∀ i, V i → Vec m) (Q : I → Rotation m),
    White p h ∧ (∀ i, White p (f i ∘ v i)) ∧ ∑ i, err p h (Q i ∘ (f i ∘ v i)) ≤ b

theorem star_sum_iff (hp : ∀ s, 0 < p s) (v : ∀ i, S → V i) (m : ℕ) (b : ℝ) :
    StarSumOK p v m b ↔ Fits p v m ∧
      ∃ h : S → Vec m, White p h ∧ ∑ i, targetFloor p (v i) h ≤ b := by
  constructor
  · rintro ⟨h,f,Q,hh,hf,e⟩
    refine ⟨fun i => (local_dimension hp (v i)).mp ⟨f i,hf i⟩,h,hh,le_trans ?_ e⟩
    exact sum_le_sum fun i _ => target_lower hp _ hh (hf i) (Q i)
  · rintro ⟨hd,h,hh,H⟩
    choose f hf e using fun i => target_attain hp hh (hd i)
    refine ⟨h,f,fun _ => LinearIsometryEquiv.refl ℝ _,hh,hf,?_⟩
    exact le_trans (sum_le_sum fun i _ => (e i).le) H

end
end Approx
