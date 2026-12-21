import Response
import Arbitrary

/-! Loss-only test of agreement up to one orthogonal map on a finite event list.
The exact infimum is queried with bounded observations. No minimizers, continuity
in weights or a priori compact model are required. -/
namespace Stable
noncomputable section
open Align Platonic Set
open scoped Classical InnerProductSpace
variable {I S : Type} [Fintype S] {m : ℕ}

def query (A : Study S m) (b : (S → Vec m) → ℝ) :=
  value (fun p : A.D => p.val.1) (fun p : A.D => b p.val.2)

def reads (A : Study S m) (b : (S → Vec m) → ℝ) (c : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ f ∈ shownAt A δ, |b f-c| < ε

omit [Fintype S] in
theorem query_iff (A : Study S m) {b : (S → Vec m) → ℝ} (unit : ∀ f, |b f| ≤ 1)
    (c : ℝ) : slopeAtZero (query A b) c ↔ reads A b c := by
  have env : Envelope (fun p : A.D => p.val.1) (fun p : A.D => b p.val.2) (query A b) := by
    refine value_envelope (fun p => A.nn _ p.property) ?_ ⟨1,zero_lt_one,fun p => unit _⟩
    intro δ h
    obtain ⟨p,hp,l⟩ := A.low δ h
    exact ⟨⟨p,hp⟩,l⟩
  rw [response_iff env]
  constructor
  · intro h ε he
    obtain ⟨δ,d,k⟩ := h ε he
    refine ⟨δ,d,?_⟩
    rintro _ ⟨p,⟨hp,l⟩,rfl⟩
    exact k ⟨p,hp⟩ l
  intro h ε he
  obtain ⟨δ,d,k⟩ := h ε he
  exact ⟨δ,d,fun p l => k _ ⟨p.val,⟨p.property,l⟩,rfl⟩⟩

theorem read_limits (A : Study S m) {b : (S → Vec m) → ℝ} (cb : Continuous b)
    (c : ℝ) {t : ℝ} (tp : 0 < t) (bound : boundedAt A t) :
    reads A b c ↔ ∀ f ∈ zeroOutput A t, b f = c := by
  have bridge : reads A b c ↔
      Small (early A t) Prod.fst (fun p => |b p.2-c|) := by
    constructor
    · intro h ε he
      obtain ⟨δ,d,k⟩ := h ε he
      exact ⟨δ,d,fun p hp l => k _ ⟨p,⟨hp.1,l⟩,rfl⟩⟩
    intro h ε he
    obtain ⟨δ,d,k⟩ := h ε he
    refine ⟨min t δ,lt_min tp d,?_⟩
    rintro _ ⟨p,⟨hp,l⟩,rfl⟩
    obtain ⟨u,v⟩ := lt_min_iff.mp (show p.1 < min t δ from l)
    exact k p ⟨hp,u⟩ v
  have ca : Continuous (fun p : ℝ × (S → Vec m) => |b p.2-c|) :=
    ((cb.comp continuous_snd).sub continuous_const).abs
  have compact : IsCompact (closure (early A t)) := (restrict A t tp bound).tight
  rw [bridge,small_iff compact continuous_fst ca (fun p hp => A.nn _ hp.1)]
  constructor
  · rintro k _ ⟨p,hp,rfl⟩
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (k p hp))
  intro k p hp
  have h : b p.2 = c := k _ ⟨p,hp,rfl⟩
  rw [h,sub_self,abs_zero]

def power (f : S → Vec m) := ∑ s, ‖f s‖^2
def reserve (f : S → Vec m) := 1 / (1 + power f)
def component (s t : S) (f : S → Vec m) := gram f s t * reserve f

theorem power_nn (f : S → Vec m) : 0 ≤ power f :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem row_power (f : S → Vec m) (s : S) : ‖f s‖^2 ≤ power f :=
  Finset.single_le_sum (f := fun x => ‖f x‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ s)

theorem reserve_pos (f : S → Vec m) : 0 < reserve f :=
  div_pos zero_lt_one (add_pos_of_pos_of_nonneg zero_lt_one (power_nn _))

theorem reserve_unit (f : S → Vec m) : |reserve f| ≤ 1 := by
  rw [abs_of_pos (reserve_pos f),reserve,div_le_iff₀ (by linarith [power_nn f] : 0 < 1+power f)]
  linarith [power_nn f]

theorem component_unit (s t : S) (f : S → Vec m) : |component s t f| ≤ 1 := by
  have le : |gram f s t| ≤ power f := by
    apply le_trans (abs_real_inner_le_norm _ _)
    nlinarith [row_power f s,row_power f t,sq_nonneg (‖f s‖-‖f t‖)]
  rw [component,abs_mul,abs_of_pos (reserve_pos f),reserve,← mul_div_assoc,
    div_le_iff₀ (by linarith [power_nn f] : 0 < 1+power f)]
  linarith

theorem reserve_cont : Continuous (reserve (S := S) (m := m)) := by
  have p : Continuous (power (S := S) (m := m)) :=
    continuous_finsetSum _ (fun s _ => (continuous_apply s).norm.pow 2)
  exact continuous_const.div (continuous_const.add p)
    (fun f => (show 0 < 1+power f by linarith [power_nn f]).ne')

theorem component_cont (s t : S) : Continuous (component (m := m) s t) :=
  ((continuous_apply s).inner (continuous_apply t)).mul reserve_cont

theorem common_power {F G : S → Vec m} (h : gram F = gram G) : reserve F = reserve G := by
  obtain ⟨Q,k⟩ := gram_rotation h
  simp only [reserve,power,k,Q.norm_map]

theorem recover_bounded (A : Study S m) {a : ℝ} (pos : 0 < a)
    (h : reads A reserve a) : ∃ t : ℝ, 0 < t ∧ boundedAt A t := by
  obtain ⟨t,tp,k⟩ := h _ (half_pos pos)
  refine ⟨t,tp,2/a,fun f hf => ?_⟩
  have b := (abs_lt.mp (k f hf)).1
  have h1 : a/2 < 1/(1+power f) := by
    change -(a/2) < 1/(1+power f)-a at b
    linarith
  have h2 := (lt_div_iff₀ (show 0 < 1+power f by linarith [power_nn f])).mp h1
  have h3 : 1+power f < 2/a := (lt_div_iff₀ pos).mpr (by nlinarith)
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2/a)).mpr
  intro s
  nlinarith [row_power f s,sq_nonneg (‖f s‖-1)]

end
end Stable
