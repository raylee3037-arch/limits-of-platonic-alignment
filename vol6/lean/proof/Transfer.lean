import Arbitrary
import Mathlib.Tactic.FieldSimp
/-! Train and deployment designs need not agree.
An exact last-linear-block test when training in this block is least squares. -/
namespace Stable
noncomputable section
open Align Platonic Set
open scoped Classical
variable {X W E Y S : Type} [Fintype S] {m : ℕ} [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem constant_on_fibres (T : W →ₗ[ℝ] E) (J : W →ₗ[ℝ] Y) :
    (∀ u v, T u = T v → J u = J v) ↔ LinearMap.ker T ≤ LinearMap.ker J := by
  constructor
  · intro h w hw
    exact LinearMap.mem_ker.mpr ((h w 0 (by
      rw [map_zero];exact LinearMap.mem_ker.mp hw)).trans (map_zero J))
  intro h u v he
  rw [← sub_eq_zero,← map_sub]
  exact LinearMap.mem_ker.mp (h (LinearMap.mem_ker.mpr (by rw [map_sub,he,sub_self])))

theorem kernel_unbounded (T : W →ₗ[ℝ] E) (J : W →ₗ[ℝ] Y)
    (bad : ¬ LinearMap.ker T ≤ LinearMap.ker J) (w : W) (R : ℝ) :
    ∃ u, T u = T w ∧ R < ‖J u‖ := by
  obtain ⟨v,hv,hne⟩ := Set.not_subset.mp bad
  have vz := LinearMap.mem_ker.mp hv
  have pos : 0 < ‖J v‖ := norm_pos_iff.mpr (fun z => hne (LinearMap.mem_ker.mpr z))
  let t := (|R|+1+‖J w‖)/‖J v‖
  have tp : 0 < t := div_pos (by positivity) pos
  refine ⟨t • v+w,by rw [map_add,map_smul,vz,smul_zero,zero_add],?_⟩
  rw [map_add,map_smul]
  have k := norm_sub_le (t • J v+J w) (J w)
  rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos tp] at k
  dsimp only [t] at k
  rw [div_mul_cancel₀ _ pos.ne'] at k
  linarith [le_abs_self R]

theorem rescale_gain (T : W →ₗ[ℝ] E) (J : W →ₗ[ℝ] Y)
    {b r : ℝ} (rp : 0 < r) (f : ∀ w, ‖T w‖ ≤ r → ‖J w‖ ≤ b) (v : W) :
    ‖J v‖ ≤ (b/r)*‖T v‖ := by
  rcases (norm_nonneg (T v)).eq_or_lt with t|t
  · have incl : LinearMap.ker T ≤ LinearMap.ker J := by
      by_contra no
      obtain ⟨u,hu,gu⟩ := kernel_unbounded T J no (0 : W) b
      exact gu.not_ge (f u (by rw [hu,map_zero,norm_zero];exact rp.le))
    have a := LinearMap.mem_ker.mp (incl (LinearMap.mem_ker.mpr (norm_eq_zero.mp t.symm)))
    rw [a,norm_zero,← t,mul_zero]
  have hp := div_pos rp t
  have k := f ((r/‖T v‖) • v) (by
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hp,div_mul_cancel₀ _ t.ne'])
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hp] at k
  field_simp at k ⊢
  nlinarith

def UniformGain (e : X → ℝ) (T : X → W →ₗ[ℝ] E) (J : X → W →ₗ[ℝ] Y) :=
  ∃ t C : ℝ, 0 < t ∧ 0 < C ∧ ∀ x, e x < t → ∀ v, ‖J x v‖ ≤ C * ‖T x v‖

def Centered (e : X → ℝ) (b : X → S → Vec m) (H : S → Vec m) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x, e x < δ → ∃ Q : Rotation m, dist (b x) (Q ∘ H) < ε

def WithDeviation (e : X → ℝ) (T : X → W →ₗ[ℝ] E)
    (J : X → W →ₗ[ℝ] (S → Vec m)) (b : X → S → Vec m) (H : S → Vec m) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x v, e x + ‖T x v‖^2 < δ → ∃ Q : Rotation m, dist (b x + J x v) (Q ∘ H) < ε

theorem transfer_necessary (e : X → ℝ) (T : X → W →ₗ[ℝ] E)
    (J : X → W →ₗ[ℝ] (S → Vec m)) (b : X → S → Vec m) (H : S → Vec m)
    (s : WithDeviation e T J b H) : UniformGain e T J := by
  obtain ⟨δ,p,h⟩ := s 1 zero_lt_one
  obtain ⟨r,rp,rh⟩ := exists_between (lt_min (half_pos p) zero_lt_one)
  let B := 1+‖H‖
  have Bp : 0 < B := by dsimp [B];positivity
  have bounded : ∀ x v, e x + ‖T x v‖^2 < δ → ‖b x + J x v‖ ≤ B := by
    intro x v lt
    obtain ⟨Q,k⟩ := h x v lt
    exact table_bound k
  refine ⟨δ/2,(B+B)/r,half_pos p,div_pos (add_pos Bp Bp) rp,fun x hx => ?_⟩
  apply rescale_gain (T x) (J x) (b := B+B) rp
  intro v hv
  obtain ⟨rδ,r1⟩ := lt_min_iff.mp rh
  have u := bounded x v (by nlinarith [norm_nonneg (T x v)])
  have w := bounded x 0 (by rw [map_zero,norm_zero];nlinarith)
  rw [map_zero,add_zero] at w
  have k := norm_sub_le (b x + J x v) (b x)
  rw [add_sub_cancel_left] at k
  exact k.trans (add_le_add u w)

theorem transfer_iff (e : X → ℝ) (nn : ∀ x, 0 ≤ e x) (T : X → W →ₗ[ℝ] E)
    (J : X → W →ₗ[ℝ] (S → Vec m)) (b : X → S → Vec m) (H : S → Vec m) :
    WithDeviation e T J b H ↔ Centered e b H ∧ UniformGain e T J := by
  constructor
  · intro h
    refine ⟨?_,transfer_necessary e T J b H h⟩
    intro ε he
    obtain ⟨δ,p,k⟩ := h ε he
    refine ⟨δ,p,fun x hx => ?_⟩
    simpa using k x 0 (by simpa using hx)
  rintro ⟨base,⟨t,C,tp,Cp,g⟩⟩ ε he
  obtain ⟨δ,p,k⟩ := base _ (half_pos he)
  have ep := div_pos (half_pos he) Cp
  refine ⟨min (min t δ) ((ε/2/C)^2),lt_min (lt_min tp p) (sq_pos_of_pos ep),?_⟩
  intro x v hx
  obtain ⟨a,r⟩ := lt_min_iff.mp hx
  obtain ⟨l,d⟩ := lt_min_iff.mp ((le_add_of_nonneg_right (sq_nonneg _)).trans_lt a)
  have small : ‖T x v‖ < ε/2/C := by nlinarith [nn x]
  have z := (lt_div_iff₀ Cp).mp small
  rw [mul_comm] at z
  have j := (g x l v).trans_lt z
  obtain ⟨Q,hQ⟩ := k x d
  refine ⟨Q,lt_of_le_of_lt (dist_triangle _ (b x) _) ?_⟩
  rw [dist_eq_norm,add_sub_cancel_left]
  linarith

end
end Stable
