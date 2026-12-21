import Honest

/-! Quantifiers over independently chosen fits. There is no prescribed
choice of coordinates in the definition of Universal. -/
namespace Relations
noncomputable section
open Finset Matrix
open scoped InnerProductSpace Matrix
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ}

def Universal (p : Game E F m) (best : Frame E m → Frame F m → Prop) :=
  (∃ f g, best f g) ∧ (∀ f g, best f g → requested p f g) ∧
  ∀ f g x y, best f g → best x y → ∃ R, Orth R ∧ x=act R f ∧ y=act R g

variable {p : Game E F m} {best : Frame E m → Frame F m → Prop} {h : Head E F m}

theorem universal_of_anchored (t : AllAnchored p best) : Universal p best := by
  refine ⟨⟨_,_,t.1⟩,?_,?_⟩
  · intro f g fit
    obtain ⟨R,o,l,r⟩ := t.2 f g fit
    exact ⟨⟨R,o,l⟩,⟨R,o,r⟩⟩
  · intro f g x y a b
    obtain ⟨A,ha,rfl,rfl⟩ := t.2 f g a
    obtain ⟨B,hb,rfl,rfl⟩ := t.2 x y b
    have mA : Aᵀ*A=1 := mul_eq_one_comm.mp (show A*Aᵀ=1 from ha)
    refine ⟨B*Aᵀ,orth_mul hb (orth_transpose ha),?_,?_⟩ <;>
      rw [act_mul,Matrix.mul_assoc,mA,Matrix.mul_one]

theorem universal_raw_iff : Universal p (RawFit p) ↔ AllAnchored p (RawFit p) := by
  refine ⟨fun t => ?_,universal_of_anchored⟩
  obtain ⟨f,g,b⟩ := t.1
  have base : RawFit p p.u p.v :=
    ⟨⟨p.hu,p.hv⟩, fun x y w => (b.2 x y w).trans (requested_raw p (t.2.1 _ _ b))⟩
  exact ⟨base,fun x y best => t.2.2 _ _ x y base best⟩

theorem universal_head_iff (rich : DiagonalOK h) (closed : WholeHead p h) :
    Universal p (Fit p h) ↔ AllAnchored p (Fit p h) := by
  refine ⟨fun t => ?_,universal_of_anchored⟩
  obtain ⟨f,g,b⟩ := t.1
  obtain ⟨z,w,hz,hb⟩ := b.2
  have base : Fit p h p.u p.v := by
    refine ⟨⟨p.hu,p.hv⟩,_,_,rich _ _ (strength p),?_⟩
    intro x y v u wx c
    rw [reference_pay]
    exact (hb _ _ _ _ wx c).trans (requested_pay p closed (t.2.1 _ _ b) hz)
  exact ⟨base,fun x y best => t.2.2 _ _ x y base best⟩

def NoRival (p : Game E F m) :=
  ∀ f g, whitened f g →
    (∀ j, 2*strength p j ≤ rawRow p.u p.v p.K p.L p.a p.b (f j) (g j)) →
    anchored p f g

theorem no_raw_rival (t : Universal p (RawFit p)) : NoRival p := by
  intro f g w a
  have best := universal_raw_iff.mp t
  apply best.2
  refine ⟨w,fun x y q => (best.1.2 x y q).trans ?_⟩
  rw [reference_raw]
  exact sum_le_sum fun i _ => a i

theorem no_pred_rival (rich : DiagonalOK h) (closed : WholeHead p h)
    (t : Universal p (Fit p h)) : NoRival p := by
  intro f g w a
  have best := (universal_head_iff rich closed).mp t
  obtain ⟨z,v,hz,hv⟩ := best.1.2
  have mx := requested_pay p closed (t.2.1 _ _ best.1) hz
  apply best.2
  refine ⟨w,_,_,rich _ _ (strength p),?_⟩
  intro x y q r wo hx
  refine ((hv _ _ _ _ wo hx).trans mx).trans ?_
  unfold pay diagOut
  apply sum_le_sum
  intro j _
  rw [pay_row_diag p (w.1.norm_eq_one j) (w.2.norm_eq_one j)]
  nlinarith only [mul_le_mul_of_nonneg_left (a j) (strength_pos p j).le]

end
end Relations
