import Residual
import ProductChoice

/-! Training on the six-state phase together with the released device
record. The objective is the population loss itself. The conclusion
quantifies over all triples of independent optimizers. -/
namespace Suspension
noncomputable section
open Finset Align Approx Platonic
open scoped InnerProductSpace

variable {R : Type} [Fintype R]
def recordPairs (p d : R → ℝ) (l k a : ℝ) :=
  coupledPairs (productMass sixth p) (phaseSix ∘ Prod.fst) (d ∘ Prod.snd) l k a

def GoodFeedback (p d : R → ℝ) (l k a : ℝ) :=
  let best := FitsLoss (productMass sixth p) (recordPairs p d l k a) (m:=2)
  (∃ f, best f) ∧
    ∀ f : Fin 3 → Digit × R → Vec 2, (∀ i, best (f i)) →
      ∃ Q : Fin 3 → Rotation 2, ∀ i j x r s, Q i (f i (x,r))=Q j (f j (x,s))

variable {p d : R → ℝ} {l k a : ℝ}

theorem record_center (hd : wt p d=0) :
    wt (productMass sixth p) (d ∘ Prod.snd)=0 := by
  unfold wt at *
  simp only [productMass,Fintype.sum_prod_type,Function.comp_apply,mul_assoc,
    ← mul_sum,hd,mul_zero,sum_const_zero]

theorem record_orth (hd : wt p d=0) (f : Digit → ℝ) :
    jointInner (productMass sixth p) (d ∘ Prod.snd) (f ∘ Prod.fst)=0 := by
  unfold wt at hd
  simp only [jointInner,productMass,Fintype.sum_prod_type,Function.comp_apply,
    ← sum_mul]
  simp only [mul_assoc,← mul_sum,hd,mul_zero,zero_mul,sum_const_zero]

theorem record_valid (total : ∑ r, p r=1) (hd : wt p d=0)
    (nn : ∀ x y, 0≤recordPairs p d l k a x y) :
    PositivePairs (productMass sixth p) (recordPairs p d l k a) := by
  apply coupled_valid (white_first total six_white) _ (record_center hd) nn
  simp only [productMass,Fintype.sum_prod_type,← mul_sum,total,mul_one,sixth_total]

theorem feedback_iff (hp : ∀ r, 0<p r) (total : ∑ r, p r=1) (hd : wt p d=0)
    (pos : 0<l) (coupled : 0<a) (kn : 0≤k)
    (nn : ∀ x y, 0≤recordPairs p d l k a x y) :
    GoodFeedback p d l k a ↔ ∀ r, d r=0 := by
  have law := record_valid total hd nn
  have pp (x : Digit × R) : 0<productMass sixth p x := mul_pos (sixth_pos _) (hp _)
  have hw := white_first total six_white
  have hz := record_center hd
  have ho (i : Fin 2) :
      jointInner (productMass sixth p) (d ∘ Prod.snd) (atCol (phaseSix ∘ Prod.fst) i)=0 :=
    record_orth hd (atCol phaseSix i)
  constructor
  · rintro ⟨⟨f,bf⟩,hall⟩ r
    obtain ⟨Q,q⟩ := hall (fun _ => f) (fun _ => bf)
    have eq (i : Fin 2) : atCol f i=(fun x => f (x,r) i) ∘ Prod.fst := by
      funext x
      exact congrArg (fun v : Vec 2 => v i) ((Q 0).injective ((q 0 1 x.1 x.2 r).trans (q 0 1 x.1 r r).symm))
    have pure (i : Fin 2) :
        jointInner (productMass sixth p) (atCol f i) (d ∘ Prod.snd)=0 := by
      rw [ji_comm,eq]
      exact record_orth hd _
    exact residual_necessary pos coupled kn pp hw hz ho law bf pure (0,r)
  intro h
  have z (x : Digit × R) : (d ∘ Prod.snd) x=0 := h x.2
  obtain ⟨f,bf,_⟩ := (residual_zero_iff pos coupled kn pp hw hz ho law).mpr z
  refine ⟨⟨f,bf⟩,fun F bF => ?_⟩
  choose A u using fun i => residual_all pp hw pos law z (bF i)
  exact ⟨fun i => (A i).symm,fun i j x r s => by simp [u]⟩
end
end Suspension
