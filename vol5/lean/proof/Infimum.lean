import Density

/-! For unrestricted forecast values the infimum is spectral, whether
or not a minimizing pair exists. The input marginal need not equal
the future marginal. The encoder is white under the future marginal. -/
namespace Platonic
noncomputable section
open Align Approx Function Finset Module Filter
open scoped InnerProductSpace Classical Topology
variable {U X A : Type} [Fintype U] [Fintype X] {m : ℕ}

def Canonical (d : Forecast U X A) :=
  ∀ u v, d.x u = d.x v → d.action u = d.action v → d.k u = d.k v

theorem centered_separates {p : X → ℝ} (hp : ∀ x, 0 < p x) (e : ∑ x, p x = 1)
    {x y : X} (h : ∀ v ∈ centered p, valueAt p x v = valueAt p y v) : x=y := by
  let a (z : X) := (if z=x then 1 else 0) - p x
  have b : liftCol p a ∈ centered p := by
    rw [lift_center hp]
    simp [a,mul_sub,sum_sub_distrib,← sum_mul,e]
  have c (z : X) : valueAt p z (liftCol p a) = a z :=
    mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hp z)).ne'
  have g := h _ b
  rw [c,c] at g
  by_contra ne
  simp [a,Ne.symm ne] at g

theorem centered_stable (d : Forecast U X A) (a : Canonical d)
    {p : X → ℝ} (hp : ∀ x, 0 < p x) (e : ∑ x, p x = 1) :
    prune (forecastTests d p) (centered p) = centered p := by
  refine le_antisymm (prune_le _ _) ?_
  intro v hv
  refine ⟨hv,fun j h => ?_⟩
  have q := centered_separates hp e (x := d.x j.val.1) (y := d.x j.val.2)
    (fun w hw => sub_eq_zero.mp (h w hw))
  change expectAt d p j.val.1 v - expectAt d p j.val.2 v = 0
  unfold expectAt
  rw [a _ _ q j.property,sub_self]

def readBack (p : X → ℝ) (u : Fin m → Space X) (x : X) : Vec m :=
  WithLp.toLp 2 fun j => valueAt p x (u j)

omit [Fintype X] in
theorem readBack_cols {p : X → ℝ} (hp : ∀ x, 0 < p x) (u : Fin m → Space X) :
    cols p (readBack p u) = u := by
  funext j
  ext x
  exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hp x)).ne'

omit [Fintype X] in
theorem readBack_realize {p : X → ℝ} (hp : ∀ x, 0 < p x) (f : X → Vec m) :
    readBack p (cols p f) = f := by
  funext x
  ext j
  exact read_col hp f j x

theorem readBack_continuous (p : X → ℝ) :
    Continuous (readBack p (m := m)) := by
  apply continuous_pi
  intro x
  unfold readBack
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    (valueAt p x).continuous_of_finiteDimensional.comp (continuous_apply j))

theorem compatible_dense (d : Forecast U X A) (a : Canonical d)
    {p : X → ℝ} (hp : ∀ x, 0 < p x) (e : ∑ x, p x = 1) (k : Fin m)
    {f : X → Vec m} (hf : White p f) :
    f ∈ closure {z | White p z ∧ Compatible d z} := by
  let _ : Fintype (contexts d) := by unfold contexts;infer_instance
  have h := (white_cols hp).mp hf
  have u : cols p f ∈ anchored (centered p) ∅ (cols p f) := ⟨h.1,h.2,by simp⟩
  obtain ⟨F,l,g⟩ := perturb_on_stable _ (centered_stable d a hp e) u
    (show k ∉ (∅ : Set (Fin m)) from by simp)
  have hl := (readBack_continuous p).continuousAt.tendsto.comp l
  rw [readBack_realize hp] at hl
  refine mem_closure_of_tendsto hl ?_
  filter_upwards [g] with r hr
  change White p (readBack p (F r)) ∧ Compatible d (readBack p (F r))
  rw [white_cols hp,consistency_iff d hp,readBack_cols hp]
  exact ⟨⟨hr.1.1,hr.1.2.1⟩,hr.2⟩

theorem cost_continuous (π : X → X → ℝ) :
    Continuous (positiveCost (m := m) π) := by
  unfold positiveCost
  fun_prop

def predValues (d : Forecast U X A) (p : X → ℝ) (m : ℕ) :=
  {z : ℝ | ∃ f : X → Vec m, White p f ∧ ∃ g, z = predCost d f g}

theorem spectral_inf (d : Forecast U X A) (a : Canonical d) (t : Native X m)
    (h : t.π = twins d) (k : Fin m) :
    IsGLB (predValues d t.p m) (positiveCost t.π t.base / 2) := by
  constructor
  · rintro _ ⟨f,hf,g,rfl⟩
    have lo := oracle_le d f g
    rw [← h] at lo
    exact (div_le_div_of_nonneg_right ((native_attains t).2 f hf) (by norm_num : (0:ℝ) ≤ 2)).trans lo
  intro b hb
  have closed : IsClosed {f : X → Vec m | b ≤ positiveCost t.π f / 2} :=
    isClosed_le continuous_const ((cost_continuous t.π).div_const 2)
  refine closure_minimal ?_ closed (compatible_dense d a t.pos t.prob k t.white)
  rintro f ⟨hf,c⟩
  obtain ⟨g,e⟩ := (compatible_iff _ _).mpr c
  exact hb ⟨f,hf,g,by rw [h,e]⟩

def PredOptimal (d : Forecast U X A) (p : X → ℝ) (f : X → Vec m) :=
  White p f ∧ ∃ g, ∀ z ∈ predValues d p m, predCost d f g ≤ z

/-- This is an equivalence even when there are no optima. Existence
must then be tested separately before claiming a common representation. -/
theorem pred_optimal_iff (d : Forecast U X A) (a : Canonical d) (t : Native X m)
    (h : t.π = twins d) (k : Fin m) (f : X → Vec m) :
    PredOptimal d t.p f ↔ Optimal t f ∧ Compatible d f := by
  have e := spectral_inf d a t h k
  rw [← predictor_hits_iff d t h f]
  constructor
  · rintro ⟨w,g,hg⟩
    exact ⟨w,g,le_antisymm (e.2 hg) (e.1 ⟨f,w,g,rfl⟩)⟩
  rintro ⟨w,g,hg⟩
  exact ⟨w,g,fun z hz => hg.le.trans (e.1 hz)⟩

end
end Platonic
