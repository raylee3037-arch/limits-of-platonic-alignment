import Power
import Together

/-! A computable interval for the star objective. The operator below is the
vertical stack of all conditional expectations on the centered world.
Its squared singular spectrum is that of the sum of the view projections. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
variable {S X Y : Type} [Fintype S] {p : S → ℝ} {m : ℕ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def synth (u : Fin m → E) := (axes m).toBasis.constr ℝ u

theorem on_axis (u : Fin m → E) (j : Fin m) : synth u (axes m j) = u j := by
  unfold synth
  rw [← (axes m).coe_toBasis,Basis.constr_basis]

theorem synth_apply (z : Fin m → E) (u : Vec m) : synth z u = ∑ j, u j • z j := by
  conv_lhs => rw [← (axes m).sum_repr' u]
  simp only [map_sum,map_smul,on_axis,axes,EuclideanSpace.basisFun_inner]

theorem synth_norm {z : Fin m → E} (hz : Orthonormal ℝ z) (u : Vec m) :
    ‖synth z u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,synth_apply,
    hz.inner_sum,inner_coords]
  simp only [starRingEnd_apply,star_trivial]

theorem projected_apply (p : S → ℝ) (x : S → X) (z : Fin m → Space S) (u : Vec m) :
    projected p x z u = (view p x).orthogonalProjectionOnto (synth z u) := by
  change synth (fun j => (view p x).orthogonalProjectionOnto (z j)) u = _
  rw [synth_apply,synth_apply,map_sum]
  simp only [map_smul]

theorem captured_energy (p : S → ℝ) (x : S → X) (z : Fin m → Space S) :
    ∑ j, ‖(view p x).orthogonalProjectionOnto (z j)‖^2 =
    powerSum (projected p x z) m := by
  rw [← full_power _ (axes m) (by simp)]
  simp only [projected_apply,on_axis]

theorem anchor_window (hp : ∀ s, 0 < p s) (x : S → X) {h : S → Vec m} (hh : White p h) :
    let d := (m : ℝ) - ∑ j, ‖(view p x).orthogonalProjectionOnto (cols p h j)‖^2
    d ≤ targetFloor p x h ∧ targetFloor p x h ≤ 2*d := by
  dsimp only
  rw [captured_energy,targetFloor,support]
  let T := projected p x (cols p h)
  have ht (u : Vec m) : ‖T u‖ ≤ ‖u‖ := by
    have hz := ((white_cols hp).mp hh).1
    rw [show T u = _ from projected_apply p x (cols p h) u]
    exact ((view p x).norm_orthogonalProjectionOnto_apply_le _).trans (synth_norm hz u).le
  have hl : 2 * ky T m ≤ powerSum T m + m := by
    have e : (m : ℝ) = ∑ _ : Fin m, (1:ℝ) := by simp
    unfold ky powerSum
    rw [mul_sum,e,← sum_add_distrib]
    exact sum_le_sum fun j _ => by nlinarith only [sq_nonneg (T.singularValues j - 1)]
  constructor <;> linarith only [hl,power_le_ky T ht m]

variable {I : Type} [Fintype I] {V : I → Type}

def stack (p : S → ℝ) (v : ∀ i, S → V i) :
    view p id →ₗ[ℝ] PiLp 2 (fun _ : I => Space S) where
  toFun x := WithLp.toLp 2 (fun i => (view p (v i)).starProjection x.val)
  map_add' := by intro x y; ext i; simp
  map_smul' := by intro c x; ext i; simp

def capacity (p : S → ℝ) (v : ∀ i, S → V i) (m : ℕ) := powerSum (stack p v) m

def lossBound (p : S → ℝ) (v : ∀ i, S → V i) (m : ℕ) : ℝ :=
  (Fintype.card I : ℝ) * m - capacity p v m

theorem stack_norm (p : S → ℝ) (v : ∀ i, S → V i) (x : view p id) :
    ‖stack p v x‖^2 = ∑ i, ‖(view p (v i)).orthogonalProjectionOnto x.val‖^2 :=
  PiLp.norm_sq_eq_of_L2 _ _

theorem frame_window (hp : ∀ s, 0 < p s) (v : ∀ i, S → V i) {h : S → Vec m}
    (hh : White p h) {z : Fin m → view p id} (hz : ∀ j, cols p h j = (z j).val) :
    let d := (Fintype.card I : ℝ)*m - ∑ j, ‖stack p v (z j)‖^2
    d ≤ (∑ i, targetFloor p (v i) h) ∧ (∑ i, targetFloor p (v i) h) ≤ 2*d := by
  let a (i : I) := (m : ℝ) - ∑ j, ‖(view p (v i)).orthogonalProjectionOnto (cols p h j)‖^2
  have e : (Fintype.card I : ℝ)*m - ∑ j, ‖stack p v (z j)‖^2 = ∑ i, a i := by
    simp only [a,stack_norm,hz,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    rw [sum_comm]
  dsimp only
  rw [e,mul_sum]
  exact ⟨sum_le_sum fun i _ => (anchor_window hp (v i) hh).1,
    sum_le_sum fun i _ => (anchor_window hp (v i) hh).2⟩

omit [Fintype I] in
theorem world_room [Nonempty I] (hp : ∀ s, 0 < p s) {v : ∀ i, S → V i} (hd : Fits p v m) :
    m ≤ finrank ℝ (view p id) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨f,hf⟩ := (local_dimension hp (v i)).mpr (hd i)
  exact (local_dimension hp id).mp ⟨f ∘ v i,hf⟩

theorem spectral_necessary (hp : ∀ s, 0 < p s) {v : ∀ i, S → V i} {b : ℝ}
    (hb : StarSumOK p v m b) : lossBound p v m ≤ b := by
  obtain ⟨_,h,hh,e⟩ := (star_sum_iff hp v m b).mp hb
  obtain ⟨u,hu,eq⟩ := decode hp id (f := h) hh
  exact (sub_le_sub_left (power_upper (stack p v) hu) _).trans
    ((frame_window hp v hh eq).1.trans e)

theorem spectral_sufficient [Nonempty I] (hp : ∀ s, 0 < p s) {v : ∀ i, S → V i}
    (hd : Fits p v m) : StarSumOK p v m (2 * lossBound p v m) := by
  obtain ⟨u,hu,e⟩ := power_attain (stack p v) (world_room hp hd)
  obtain ⟨h,hh,eq⟩ := encode hp id hu
  refine (star_sum_iff hp v m _).mpr ⟨hd,h,hh,?_⟩
  rw [lossBound,capacity,← e]
  exact (frame_window hp v hh eq).2

end
end Approx
