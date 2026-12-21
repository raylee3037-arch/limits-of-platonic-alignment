import ContextRisk

/-! Application to all admissible encoders of the old tensor. -/
namespace Align
noncomputable section
open Finset Blind
variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ} {z : I} {B C : Sq I}

theorem heavy_white (p : Pair z B C) (hd : 4 ≤ Fintype.card I) (f : I × I → Vec m) :
    let T := both B C (heavy z)
    let W := marginal (contextWeight z B C) (fun _ => unif I)
    (White (law T) (f ∘ leftView T) ↔ White W f) ∧
    (White (law T) (f ∘ rightView T) ↔ White W f) := by
  constructor
  · unfold White
    simp only [Function.comp_apply]
    exact and_congr (forall_congr' fun i => by rw [(heavy_marginals p hd (fun a => f a i)).1])
      (forall_congr' fun i => forall_congr' fun j => by
        rw [(heavy_marginals p hd (fun a => f a i * f a j)).1])
  · unfold White
    simp only [Function.comp_apply]
    exact and_congr (forall_congr' fun i => by rw [(heavy_marginals p hd (fun a => f a i)).2])
      (forall_congr' fun i => forall_congr' fun j => by
        rw [(heavy_marginals p hd (fun a => f a i * f a j)).2])

theorem context_floor (p : Pair z B C) (hd : 4 ≤ Fintype.card I)
    {x : ℝ} (hx : x ∈ attainable (both B C (heavy z)) m) :
    2*((m:ℝ)+1-Fintype.card I) ≤ x := by
  have : Nonempty I := ⟨z⟩
  have hw : ∀ _ : I, Weights (unif I) := fun _ =>
    ⟨fun i => (unif_pos i).le,unif_one I⟩
  obtain ⟨f,g,Q,hf,hg,rfl⟩ := hx
  have h := mixture_bound (f := Function.curry f) (g := Function.curry g)
    (heavy_weights p hd) hw hw ((heavy_white p hd f).1.mp hf) ((heavy_white p hd g).2.mp hg) Q
  unfold contextRisk leftView rightView
  rw [heavy_average p hd (fun a j k => ‖f (a,j) - Q (g (a,k))‖^2)]
  exact h

theorem context_weight_pos (p : Pair z B C) (hd : 4 ≤ Fintype.card I) (a : I) :
    0 < contextWeight z B C a := by
  have : Nonempty (Event (both B C (heavy z))) :=
    ⟨⟨(z,z,z),heavy_support p hd z z z⟩⟩
  have hd' : (4 : ℝ) ≤ Fintype.card I := by exact_mod_cast hd
  apply div_pos _ (total_pos _)
  apply mul_pos _ (by positivity)
  rw [weight_sq]; split <;> linarith

end
end Align
