import Together
import PairStats
import CenterGap

/-! The scalar uniform computations use exactly the same loss as the
general existence tests. The functions below retain the explicit rotations. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
open scoped BigOperators
variable {S U : Type} [Fintype S]

def weight (S : Type) [Fintype S] (_ : S) : ℝ := 1 / Fintype.card S

theorem weight_pos (s : S) : 0 < weight S s := by
  have : Nonempty S := ⟨s⟩
  exact one_div_pos.mpr (by exact_mod_cast Fintype.card_pos)

theorem uniform_avg (f : S → ℝ) : (∑ s, weight S s * f s) = 𝔼 s, f s := by
  rw [Fintype.expect_eq_sum_div_card]
  simp only [weight,← mul_sum,div_eq_inv_mul,mul_one]

theorem weight_one (S : Type) [Fintype S] [Nonempty S] : ∑ s, weight S s = 1 := by
  simpa only [mul_one,Fintype.expect_const] using uniform_avg (fun _ : S => 1)

def line (a : ℝ) : Vec 1 := WithLp.toLp 2 (fun _ => a)

theorem unit_white (f : S → Vec 1) :
    White (weight S) f ↔ unit (fun s => f s 0) := by
  simp only [White,unit,energy,dotM,Fin.forall_fin_one,uniform_avg,ite_true]

theorem line_white {f : S → ℝ} (hf : unit f) : White (weight S) (line ∘ f) :=
  (unit_white _).mpr hf

theorem scalar_err (f g : S → Vec 1) :
    err (weight S) f g = 𝔼 s, (f s 0 - g s 0)^2 := by
  rw [err,uniform_avg]
  apply expect_congr rfl
  intro s _
  rw [← real_inner_self_eq_norm_sq,inner_coords,Fin.sum_univ_one,PiLp.sub_apply,sq]

theorem scalar_edge {x y : S → U} {b : ℝ} (hb : IsLeast (edgeValues x y) b) (t : ℝ) :
    PairOK (weight S) x y 1 t ↔ b ≤ t := by
  constructor
  · rintro ⟨f,g,Q,hf,hg,e⟩
    rw [scalar_err] at e
    refine le_trans (hb.2 ?_) e
    exact ⟨fun a => f a 0,fun a => Q (g a) 0,(unit_white _).mp hf,
      (unit_white _).mp (white_rotate hg Q),rfl⟩
  · intro ht
    obtain ⟨f,g,hf,hg,e⟩ := hb.1
    refine ⟨line ∘ f,line ∘ g,LinearIsometryEquiv.refl ℝ _,line_white hf,line_white hg,?_⟩
    rw [scalar_err]
    exact e.le.trans ht

def obs (w : Triple S U) : ∀ _ : Fin 3, S → U := ![w.x,w.y,w.z]

theorem err_symm (p : S → ℝ) {m : ℕ} (f g : S → Vec m) : err p f g = err p g f :=
  sum_congr rfl fun _ _ => by rw [norm_sub_rev]

theorem err_refl (p : S → ℝ) {m : ℕ} (f : S → Vec m) : err p f f = 0 := by
  simp [err]

theorem pair_sum_three (p : S → ℝ) {m : ℕ} (u : Fin 3 → S → Vec m) :
    pairSum p u = err p (u 0) (u 1) + err p (u 1) (u 2) + err p (u 2) (u 0) := by
  simp only [pairSum,Fin.sum_univ_three,err_refl]
  rw [err_symm p (u 1) (u 0),err_symm p (u 2) (u 1),err_symm p (u 0) (u 2)]
  ring

theorem triple_sum (w : Triple S U) (f : Fin 3 → U → Vec 1) :
    pairSum (weight S) (fun i => f i ∘ obs w i) =
    3 * threeError w (fun a => f 0 a 0) (fun a => f 1 a 0) (fun a => f 2 a 0) := by
  rw [pair_sum_three,threeError]
  simp only [scalar_err,residual,Function.comp_apply]
  rw [mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]
  rfl

theorem scalar_together {w : Triple S U} {b : ℝ} (hb : IsLeast (values w) b) (t : ℝ) :
    Together (weight S) (obs w) 1 (3*t) ↔ b ≤ t := by
  constructor
  · rintro ⟨f,Q,hf,e⟩
    let g (i : Fin 3) := Q i ∘ f i
    have hg (i : Fin 3) := (unit_white _).mp (white_rotate (hf i) (Q i))
    change pairSum (weight S) (fun i => g i ∘ obs w i) ≤ 3*t at e
    rw [triple_sum] at e
    refine le_trans (hb.2 ?_) (le_of_mul_le_mul_left e (by norm_num : (0:ℝ)<3))
    exact ⟨fun a => g 0 a 0,fun a => g 1 a 0,fun a => g 2 a 0,hg 0,hg 1,hg 2,rfl⟩
  · intro ht
    obtain ⟨f,g,h,hf,hg,hh,e⟩ := hb.1
    let u : Fin 3 → U → Vec 1 := ![line ∘ f,line ∘ g,line ∘ h]
    refine ⟨u,fun _ => LinearIsometryEquiv.refl ℝ _,?_,?_⟩
    · intro i
      fin_cases i
      · exact line_white hf
      · exact line_white hg
      · exact line_white hh
    · change pairSum (weight S) (fun i => u i ∘ obs w i) ≤ _
      rw [triple_sum]
      exact mul_le_mul_of_nonneg_left (e.le.trans ht) (by norm_num)

theorem center_sum (w : Triple S U) (p : S → Vec 1) (f : Fin 3 → U → Vec 1) :
    ∑ i, err (weight S) p (f i ∘ obs w i) = 3 *
      centerError (fun s => p s 0) (fun s => f 0 (w.x s) 0) (fun s => f 1 (w.y s) 0)
        (fun s => f 2 (w.z s) 0) := by
  rw [Fin.sum_univ_three,centerError,mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]
  simp only [scalar_err,energy,dotM,Pi.sub_apply,sq]
  rfl

theorem scalar_star {w : Triple S U} {b : ℝ} (hb : IsLeast (centers w) b) (t : ℝ) :
    StarSumOK (weight S) (obs w) 1 (3*t) ↔ b ≤ t := by
  constructor
  · rintro ⟨p,f,Q,hp,hf,e⟩
    let g (i : Fin 3) := Q i ∘ f i
    have hg (i : Fin 3) := (unit_white _).mp (white_rotate (hf i) (Q i))
    change ∑ i, err (weight S) p (g i ∘ obs w i) ≤ 3*t at e
    rw [center_sum] at e
    refine le_trans (hb.2 ?_) (le_of_mul_le_mul_left e (by norm_num : (0:ℝ)<3))
    exact ⟨fun s => p s 0,fun a => g 0 a 0,fun a => g 1 a 0,fun a => g 2 a 0,
      (unit_white _).mp hp,hg 0,hg 1,hg 2,rfl⟩
  · intro ht
    obtain ⟨p,f,g,h,hp,hf,hg,hh,e⟩ := hb.1
    let u : Fin 3 → U → Vec 1 := ![line ∘ f,line ∘ g,line ∘ h]
    refine ⟨line ∘ p,u,fun _ => LinearIsometryEquiv.refl ℝ _,line_white hp,?_,?_⟩
    · intro i
      fin_cases i
      · exact line_white hf
      · exact line_white hg
      · exact line_white hh
    · change ∑ i, err (weight S) (line ∘ p) (u i ∘ obs w i) ≤ _
      rw [center_sum]
      exact mul_le_mul_of_nonneg_left (e.le.trans ht) (by norm_num)

end
end Approx
