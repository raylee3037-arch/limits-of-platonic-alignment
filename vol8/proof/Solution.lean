import Predict

/-! Sufficiency for every global optimizer. No positivity assumption
on the spectrum of the paired input operator. -/
namespace Relations
noncomputable section
open Finset
open scoped InnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ}
variable {p : Game E F m} {r : ℝ}

structure Isolated (p : Game E F m) : Prop where
  left : CrossClean p.K p.u p.v p.s
  right : CrossClean p.L p.v p.u p.s

structure Strict (p : Game E F m) (r : ℝ) : Prop extends Isolated p where
  positive : ∀ i, 0<p.s i
  nn : 0≤r
  cap : Ceiling p.K p.v r
  revcap : Ceiling p.L p.u r
  gap : ∀ i, p.b*r < strength p i

def AllAnchored (p : Game E F m) (best : Frame E m → Frame F m → Prop) :=
  best p.u p.v ∧ ∀ f g, best f g → anchored p f g

theorem raw_expose (z : Strict p r) (f : Frame E m) (g : Frame F m) (w : whitened f g) :
    raw p f g ≤ raw p p.u p.v ∧ (raw p p.u p.v ≤ raw p f g → anchored p f g) := by
  have h := trace_ceiling p.hu p.hv w.1 w.2 z.gap (d:=fun i => p.b*p.s i)
    (fun i => mul_pos p.hb (z.positive i))
  have e : raw p f g ≤ ∑ j, boundRow p.u p.v (strength p)
      (fun i => p.b*p.s i) (p.b*r) (f j) (g j) :=
    sum_le_sum fun j _ => raw_bound p.dual z.left z.right p.hu p.hv p.hb.le z.nn z.cap
      (w.1.norm_eq_one j) (w.2.norm_eq_one j) p.a
  rw [reference_raw]
  exact ⟨e.trans h.1,fun q => h.2 (q.trans e)⟩

theorem raw_solution (z : Strict p r) : AllAnchored p (RawFit p) := by
  refine ⟨⟨⟨p.hu,p.hv⟩, fun f g w => (raw_expose z f g w).1⟩,?_⟩
  intro f g best
  exact (raw_expose z f g best.1).2 (best.2 _ _ ⟨p.hu,p.hv⟩)

theorem pay_expose (z : Strict p r) (f : Frame E m) (g : Frame F m)
    (x : Frame E m) (y : Frame F m) (w : whitened f g) :
    pay p f g x y ≤ ∑ i, 2*(strength p i)^2 ∧
      ((∑ i, 2*(strength p i)^2) ≤ pay p f g x y → anchored p f g) := by
  have gap (i) : (p.b*r)^2 < (strength p i)^2 :=
    pow_lt_pow_left₀ (z.gap i) (mul_nonneg p.hb.le z.nn) (by decide : 2≠0)
  have pos (i) : 0 < 2*p.a*p.b*p.s i :=
    mul_pos (mul_pos (mul_pos (by norm_num) p.ha) p.hb) (z.positive i)
  have h := trace_ceiling p.hu p.hv w.1 w.2 gap pos
  have e : pay p f g x y ≤ ∑ j, boundRow p.u p.v (fun i => (strength p i)^2)
      (fun i => 2*p.a*p.b*p.s i) ((p.b*r)^2) (f j) (g j) :=
    (pay_upper p _ _ _ _).trans (sum_le_sum fun j _ => power_bound p.dual z.left z.right
      p.hu p.hv z.cap z.revcap (w.1.norm_eq_one j) (w.2.norm_eq_one j) p.a p.b)
  exact ⟨e.trans h.1,fun q => h.2 (q.trans e)⟩

theorem prediction_solution (z : Strict p r) {h : Head E F m} (rich : DiagonalOK h) :
    AllAnchored p (Fit p h) := by
  constructor
  · refine ⟨⟨p.hu,p.hv⟩,_,_,rich _ _ (strength p),?_⟩
    intro f g x y w _
    rw [reference_pay]
    exact (pay_expose z f g x y w).1
  · rintro f g ⟨w,x,y,_,best⟩
    have a := best p.u p.v _ _ ⟨p.hu,p.hv⟩ (rich _ _ (strength p))
    rw [reference_pay] at a
    exact (pay_expose z f g x y w).2 a

end
end Relations
