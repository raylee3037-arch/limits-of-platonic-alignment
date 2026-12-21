import Bridge
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The closed set of normalized orthogonal displacements includes skew
matrices at radius zero.  Its minimum controls the entire anchored orbit. -/
namespace Relations
noncomputable section
open Finset Matrix
open scoped Matrix Matrix.Norms.Elementwise
variable {C G : Type} {m : ℕ} {g : Bridges C G m}

def TangentRigid (b : Bridges C G m) :=
  ∀ A : C → Ax m, (∀ c, A c + (A c)ᵀ = 0) → Match b A → ∀ i j, A i=A j

def chord (d : ℝ) (Y : Ax m) := Y+Yᵀ+d • (Y * Yᵀ)

theorem orth_chord (d : ℝ) (Y : Ax m) :
    Orth (1 + d • Y) ↔ d • chord d Y = 0 := by
  have e : (1 + d • Y)*(1 + d • Y)ᵀ = 1 + d • chord d Y := by
    simp only [transpose_add,transpose_smul,transpose_one,add_mul,mul_add,one_mul,mul_one,
      Matrix.smul_mul,Matrix.mul_smul,chord,smul_add]
    abel
  rw [Orth,e,add_eq_left]

theorem orth_elem {A : Ax m} (h : Orth A) : ‖A‖ ≤ 1 := by
  refine (Matrix.norm_le_iff (by norm_num : (0:ℝ) ≤ 1)).mpr ?_
  intro i j
  have u := (orth_rows.mp h) i i
  simp only [ite_true] at u
  have b := single_le_sum (f:=fun k => A i k * A i k)
    (fun k _ => mul_self_nonneg _) (mem_univ j)
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith

abbrev ChordSpace (C : Type) (m : ℕ) := ℝ × (C → Ax m)
def secants (c : C) (m : ℕ) [Fintype C] : Set (ChordSpace C m) :=
  (Set.Icc (0:ℝ) 2 ×ˢ Metric.sphere 0 1) ∩
   ({p | p.2 c=0} ∩ (⋂ i, {p : ChordSpace C m | chord p.1 (p.2 i)=0}))

theorem chord_compact [Fintype C] (c : C) (m : ℕ) : IsCompact (secants c m) := by
  have hc (i : C) : Continuous (fun p : ChordSpace C m => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  refine (isCompact_Icc.prod (isCompact_sphere _ _)).inter_right
    ((isClosed_eq (hc c) continuous_const).inter (isClosed_iInter fun i => ?_))
  exact isClosed_eq (((hc i).add (hc i).matrix_transpose).add
    (continuous_fst.smul ((hc i).matrix_mul (hc i).matrix_transpose))) continuous_const

theorem matched_chord [Fintype C] (c : C) (h : RigidLabels g) (r : TangentRigid g)
    {p : ChordSpace C m} (hp : p ∈ secants c m) : ¬ Match g p.2 := by
  intro he
  have b : p.2 c=0 := hp.2.1
  have y : ‖p.2‖=1 := by simpa using (Metric.mem_sphere.mp hp.1.2)
  have eq (i : C) : chord p.1 (p.2 i)=0 := Set.mem_iInter.mp hp.2.2 i
  suffices p.2=0 by simp [this] at y
  by_cases hd : p.1=0
  · have sh (i : C) : p.2 i+(p.2 i)ᵀ=0 := by simpa [chord,hd] using eq i
    exact funext fun i => (r p.2 sh he i c).trans b
  · have o (i : C) : Orth (1 + p.1 • p.2 i) :=
      (orth_chord _ _).mpr (by rw [eq,smul_zero])
    have f : Match g (fun i => 1 + p.1 • p.2 i) := by
      intro e
      simp only [Matrix.add_mulVec,Matrix.smul_mulVec,he e]
    obtain ⟨R,_,w⟩ := h _ o f
    funext i
    have a := (w i).trans (w c).symm
    rw [b,smul_zero,add_zero,add_eq_left] at a
    exact (smul_eq_zero.mp a).resolve_left hd

variable [Fintype G]

theorem tension_cts (b : Bridges C G m) : Continuous (tension b) := by
  have a (i : C) (e : G) : Continuous (fun p : C → Ax m => (p i).mulVec (b.line e)) :=
    (continuous_apply i).matrix_mulVec continuous_const
  refine continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun j _ => ?_
  exact (((continuous_apply j).comp (a (b.src e) e)).sub
    ((continuous_apply j).comp (a (b.dst e) e))).pow 2

theorem tension_radial (b : Bridges C G m) (Y : C → Ax m) (d : ℝ) :
    tension b (fun i => 1 + d • Y i) = d^2 * tension b Y := by
  simp only [tension,Finset.mul_sum]
  refine sum_congr rfl fun e _ => sum_congr rfl fun j _ => ?_
  simp only [delta,Matrix.add_mulVec,Matrix.smul_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

variable [Fintype C]
theorem chord_floor (c : C) (h : RigidLabels g) (r : TangentRigid g) :
    ∃ a : ℝ, 0 < a ∧ ∀ p ∈ secants c m, a ≤ tension g p.2 := by
  by_cases e : (secants c m).Nonempty
  · obtain ⟨p,hp,v⟩ := (chord_compact c m).exists_isMinOn e
      ((tension_cts g).comp continuous_snd).continuousOn
    refine ⟨tension g p.2,lt_of_le_of_ne (tension_nn _ _) ?_,fun _ hq => v hq⟩
    exact fun l => matched_chord c h r hp (tension_iff.mp l.symm)
  · exact ⟨1,one_pos,fun p hp => (e ⟨p,hp⟩).elim⟩

theorem anchored_bound (Q : C → Ax m) (w : ∀ i, Orth (Q i)) :
    ‖Q - fun _ => (1 : Ax m)‖ ≤ 2 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr ?_
  intro i
  have o : Orth (1 : Ax m) := by simp [Orth]
  exact (norm_sub_le (Q i) (1:Ax m)).trans ((add_le_add (orth_elem (w i))
    (orth_elem o)).trans (le_of_eq one_add_one_eq_two))

theorem anchored_possible (c : C) (Q : C → Ax m) (b : Q c=1) (w : ∀ i, Orth (Q i))
    {d : ℝ} (hd : 0<d) (Y : C → Ax m) (hy : ‖Y‖=1)
    (e : (fun i => 1 + d • Y i)=Q) (cap : d≤2) : (d,Y) ∈ secants c m := by
  refine ⟨⟨⟨hd.le,cap⟩,Metric.mem_sphere.mpr ?_⟩,?_,Set.mem_iInter.mpr ?_⟩
  · change dist Y 0=1
    rw [dist_zero_right,hy]
  · change Y c=0
    have a : 1+d • Y c=1 := (congrFun e c).trans b
    exact (smul_eq_zero.mp (add_eq_left.mp a)).resolve_left hd.ne'
  · intro i
    have t : Orth (1+d • Y i) := by rw [show 1+d • Y i=Q i from congrFun e i];exact w i
    exact (smul_eq_zero.mp ((orth_chord d (Y i)).mp t)).resolve_left hd.ne'

theorem unit_rep {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (e : ‖x‖≠0) : ∃ y : E, ‖y‖=1 ∧ ‖x‖ • y=x := by
  refine ⟨‖x‖⁻¹ • x,?_,smul_inv_smul₀ e x⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
     inv_mul_cancel₀ e]

theorem normalized_motion {Q : C → Ax m}
    (e : ‖Q - fun _ => (1:Ax m)‖≠0) :
    ∃ Y : C → Ax m, ‖Y‖=1 ∧ (fun i => 1+‖Q - fun _ => (1:Ax m)‖ • Y i)=Q := by
  obtain ⟨Y,k,v⟩ := unit_rep _ e
  refine ⟨Y,k,?_⟩
  funext i
  have a := congrFun v i
  simp only [Pi.smul_apply,Pi.sub_apply] at a
  rw [a]
  abel


theorem secant_estimate (c : C) {a : ℝ}
    (v : ∀ p ∈ secants c m, a ≤ tension g p.2) (Q : C → Ax m) (d : ℝ) (Y : C → Ax m)
    (s : (d,Y) ∈ secants c m) (e : (fun i => 1+d • Y i)=Q) :
    a * d^2 ≤ tension g Q := by
  have k : a ≤ tension g Y := v (d,Y) s
  calc
    a * d^2 ≤ tension g Y * d^2 := mul_le_mul_of_nonneg_right k (sq_nonneg d)
    _ = d^2 * tension g Y := mul_comm _ _
    _ = tension g (fun i => 1 + d • Y i) := (tension_radial g Y d).symm
    _ = tension g Q := congrArg (tension g) e

theorem anchored_quadratic (c : C) (h : RigidLabels g) (r : TangentRigid g) :
    ∃ a : ℝ, 0 < a ∧ ∀ Q : C → Ax m, Q c=1 → (∀ i, Orth (Q i)) →
      a * ‖Q - fun _ => (1 : Ax m)‖^2 ≤ tension g Q := by
  obtain ⟨a,ha,v⟩ := chord_floor c h r
  refine ⟨a,ha,?_⟩
  intro Q b w
  rcases (norm_nonneg (Q - fun _ => (1 : Ax m))).eq_or_lt with e|e
  · rw [← e,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact tension_nn g Q
  obtain ⟨Y,hy,E⟩ := normalized_motion (Q:=Q) e.ne'
  have s := anchored_possible c Q b w e Y hy E (anchored_bound Q w)
  exact secant_estimate c v Q ‖Q - fun _ => (1 : Ax m)‖ Y s E
end
end Relations
