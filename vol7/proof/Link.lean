import Optimizer
import Channels

/-! The training problem here really uses the independent task's
population loss. The input certificates say which modes the physical
pair law realizes and which score the best record-only direction has.
The conclusion synthesizes the conditional entropy test, and, on a
cyclic port, forces both the storage bound and the hidden-state bill. -/
namespace Suspension
noncomputable section
open Finset Platonic
variable {U R X : Type} [Fintype U] [Fintype R] [Fintype X] {m : ℕ}

def RecordCap (b : R → ℝ) (J : R → R → ℝ) (z : ℝ) :=
  ∀ g, wt b g = 0 → tableScore J g ≤ z * quad b g

def Lead (b : R → ℝ) (J : R → R → ℝ) (k : ℝ) :=
  0≤k ∧ RecordCap b J k ∧ ∀ z, RecordCap b J z → k≤z

def OnPlane (d : Native X m) (H : Fin m ↪ Fin d.n) :=
  ∀ f : Admissible d, Optimal d f.val → outside d H f=0

theorem probes_for_optima {a : U → ℝ} {b : R → ℝ} {p : R → U → ℝ} {w : U → R → ℝ}
    {ρ κ : ℝ} {d : Native X m} {H : Fin m ↪ Fin d.n}
    (na : ∀ u, 0≤a u) (nb : ∀ r, 0≤b r)
    (adj : ∀ u r, b r*p r u = a u*w u r) (row : ∀ r, ∑ u, p r u=1)
    (rev : ∀ u, ∑ r, w u r=1) (best : Lead b (twoCopies a w) κ)
    (spec : Plane d H ρ κ) :
    OnPlane d H ↔ ∃ z, 0≤z ∧ z<ρ ∧
      ∀ f, wt a f=0 → -(deriv (deriv (tap b (send p f))) 0) ≤ z*quad a f := by
  rw [OnPlane,optimizer_iff spec]
  constructor
  · intro h
    exact ⟨κ,best.1,h,(probe_score_iff na nb best.1 adj row rev).mpr best.2.1⟩
  · rintro ⟨z,hz,h,t⟩
    exact lt_of_le_of_lt (best.2.2 z ((probe_score_iff na nb hz adj row rev).mp t)) h

theorem uniform_record_iff {b : R → ℝ} {p : R → U → ℝ} {w : U → R → ℝ} {z s : ℝ}
    (n0 : 0 < (Fintype.card U:ℝ)) (nb : ∀ r, 0≤b r)
    (hs : 0<s) (hz : 0≤z)
    (adj : ∀ u r, b r*p r u = (Fintype.card U:ℝ)⁻¹*w u r)
    (row : ∀ r, ∑ u, p r u=1) (rev : ∀ u, ∑ r, w u r=1) :
    Below b p z ↔ RecordCap b (renew (fun _ : U => (Fintype.card U:ℝ)⁻¹) b w s) (s*z) := by
  rw [← uniform_bound n0,transfer_iff (fun _ => (inv_pos.mpr n0).le) nb hz adj row rev]
  apply forall_congr'
  intro g
  apply imp_congr_right
  intro mean
  rw [renew_score _ _ _ s g mean,mul_assoc,mul_le_mul_iff_right₀ hs]

theorem bill_from_optima {G A B : Type} [AddGroup G] [Fintype G] [Fintype A] [Fintype B]
    {L : ℕ} {δ : G} (hl : 1 < L) (step : δ ≠ 0) (hb : 0 < Fintype.card B)
    {s ρ κ : ℝ} (hs : 0<s)
    (route : ExactRoute (readPort δ (L:=L)) A B)
    (b : R → ℝ) (p : R → Fin L → ℝ) (w : Fin L → R → ℝ) (shown : R → A)
    (nn : ∀ r, 0≤b r) (mass : ∑ r, b r=1)
    (adj : ∀ u r, b r*p r u = (L:ℝ)⁻¹*w u r)
    (row : ∀ r, ∑ u, p r u=1) (rev : ∀ u, ∑ r, w u r=1)
    (support : ∀ r u, p r u ≠ 0 → ∃ (x : G × Fin L) (j : B), x.2 = u ∧ route.live x (shown r,j))
    {d : Native X m} {H : Fin m ↪ Fin d.n} (spec : Plane d H ρ κ)
    (best : Lead b (renew (fun _ : Fin L => (L:ℝ)⁻¹) b w s) κ)
    (trained : OnPlane d H) :
    Fintype.card G * L ≤ Fintype.card A * Fintype.card B ∧
      s*L < (Fintype.card B:ℝ)*(s+((L:ℝ)-1)*ρ) := by
  have n : 0 < (Fintype.card (Fin L):ℝ) := by
    rw [Fintype.card_fin];exact_mod_cast (show 0<L by omega)
  have h := uniform_record_iff n nn hs (div_nonneg best.1 hs.le)
    (p:=p) (w:=w) (by simpa using adj) row rev
  rw [Fintype.card_fin,mul_div_cancel₀ _ hs.ne'] at h
  exact carry_bill hl step hb hs route b p shown nn mass row support
    ⟨κ/s,h.mpr best.2.1,by rw [mul_div_cancel₀ _ hs.ne'];exact (optimizer_iff spec).mp trained⟩

end
end Suspension
