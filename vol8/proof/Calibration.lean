import Bridge

/-! The Rayleigh objective of the partial calibration experiment, written
in its measured coordinates. Each local output can leave the target space. -/
namespace Relations
noncomputable section
open Finset
variable {C G E : Type} [Fintype C] [Fintype G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

def localWhite (f : C → Frame E m) := ∀ i, Orthonormal ℝ (f i)
def axes (h f : C → Frame E m) := fun i => coord (h i) (f i)
def shortfall (h f : C → Frame E m) :=
  ∑ i, ∑ j, (1-rowPower (axes h f i) j)
def calibratedLoss (g : Bridges C G m) (h f : C → Frame E m) (l b : ℝ) :=
  l*shortfall h f + b*tension g (axes h f)
def lowest (g : Bridges C G m) (h f : C → Frame E m) (l b : ℝ) :=
  localWhite f ∧ ∀ v, localWhite v → calibratedLoss g h f l b ≤ calibratedLoss g h v l b

variable {h f : C → Frame E m} {g : Bridges C G m} {l b : ℝ}

omit [Fintype C] in
theorem actions_white (hw : localWhite h) {a : C → Ax m} (a₀ : ∀ i, Orth (a i)) :
    localWhite (fun i => act (a i) (h i)) :=
  fun i => (act_white (hw i)).mpr (a₀ i)

theorem axes_zero (h₀ : localWhite h) (f₀ : localWhite f) :
    0 ≤ shortfall h f :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => sub_nonneg.mpr (coord_cap (h₀ i) (f₀ i) j)

theorem exactly_calibrated (hw : localWhite h) {a : C → Ax m} (a₀ : ∀ i, Orth (a i))
    (ok : Match g a) :
    calibratedLoss g h (fun i => act (a i) (h i)) l b = 0 := by
  have z : axes h (fun i => act (a i) (h i))=a := funext fun i => coord_act (hw i) _
  simp only [calibratedLoss,shortfall,z,tension_iff.mpr ok,row_orth (a₀ _),
    sub_self,sum_const_zero,mul_zero,add_zero]

theorem all_calibrated (hw : localWhite h) (hl : 0<l) (hb : 0<b) :
    lowest g h f l b ↔
    ∃ a : C → Ax m,(∀ i, Orth (a i)) ∧ Match g a ∧ ∀ i,f i=act (a i) (h i) := by
  have bound (v : C → Frame E m) (hv : localWhite v) :
      0 ≤ calibratedLoss g h v l b :=
    add_nonneg (mul_nonneg hl.le (axes_zero hw hv))
      (mul_nonneg hb.le (tension_nn g (axes h v)))
  constructor
  · rintro ⟨wf,best⟩
    have one : ∀ _i : C, Orth (1:Ax m) := fun _ => by simp [Orth]
    have z := best _ (actions_white hw (a:=fun _ => 1) one)
    rw [exactly_calibrated hw one (tension_iff.mp (tension_constant g 1))] at z
    unfold calibratedLoss at z
    have z₀ := (mul_nonneg hl.le (axes_zero hw wf))
    have z₁ := mul_nonneg hb.le (tension_nn g (axes h f))
    have za : shortfall h f=0 :=
      (mul_eq_zero.mp (by linarith : l*shortfall h f=0)).resolve_left hl.ne'
    have zb : tension g (axes h f)=0 :=
      (mul_eq_zero.mp (by linarith : b*tension g (axes h f)=0)).resolve_left hb.ne'
    have cap (i : C) (j) : 0 ≤ 1-rowPower (axes h f i) j :=
      sub_nonneg.mpr (coord_cap (hw i) (wf i) j)
    have eqs (i : C) (j : Fin m) : rowPower (axes h f i) j=1 := by
      have a := single_le_sum (f:=fun k => 1-rowPower (axes h f i) k)
        (fun k _ => cap i k) (mem_univ j)
      have c := single_le_sum (f:=fun w => ∑ k, (1-rowPower (axes h f w) k))
        (fun w _ => sum_nonneg fun k _ => cap w k) (mem_univ i)
      change ∑ k, (1-rowPower (axes h f i) k) ≤ shortfall h f at c
      linarith [cap i j]
    exact ⟨axes h f,fun i => (full_rows (hw i) (wf i) (eqs i)).2,
      tension_iff.mp zb,fun i => (full_rows (hw i) (wf i) (eqs i)).1⟩
  · rintro ⟨a,ha,ma,fa⟩
    have e : f=fun i => act (a i) (h i) := funext fa
    rw [e]
    refine ⟨actions_white hw ha, fun v hv => ?_⟩
    rw [exactly_calibrated hw ha ma]
    exact bound v hv

theorem calibration_iff (g : Bridges C G m) (hw : localWhite h) (hl : 0<l) (hb : 0<b) :
    (∀ f, lowest g h f l b → ∃ R,Orth R ∧ ∀ i,f i=act R (h i)) ↔ RigidLabels g := by
  constructor
  · intro r a o e
    obtain ⟨R,fit,v⟩ := r (fun i => act (a i) (h i))
      ((all_calibrated hw hl hb).mpr ⟨a,o,e,fun _ => rfl⟩)
    exact ⟨R,fit,fun i => act_unique (hw i) (v i)⟩
  · intro r f opt
    obtain ⟨a,o,e,z⟩ := (all_calibrated hw hl hb).mp opt
    obtain ⟨R,fit,v⟩ := r a o e
    exact ⟨R,fit,fun i => (z i).trans (by rw [v i])⟩

end
end Relations
