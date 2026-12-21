import Limits
import Population

/-! All independently trained encoders with arbitrary prediction tables.
This version tests actual spectral frames with explicit linear equality
implications. It does not replace them by the unpruned oracle. -/
namespace Platonic
noncomputable section
open Align Approx
open scoped InnerProductSpace Classical
variable {I S G : Type} {X U A : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (U i)]
  {m : ℕ}

structure Learned (U X A : Type) [Fintype U] [Fintype X] (m : ℕ) where
  d : Forecast U X A
  canonical : Canonical d
  certificate : Native X m
  futureLaw : certificate.p = future d
  oracle : certificate.π = twins d
  slot : Fin m

def predTrained (l : ∀ i, Learned (U i) (X i) (A i) m)
    (v : ∀ i, S → X i) (i : I) :=
  {u : S → Vec m | ∃ f, PredOptimal (l i).d (l i).certificate.p f ∧ u = f ∘ v i}

def validCols {B D H : Type} [Fintype B] [Fintype D] (l : Learned B D H m)
    (u : Fin m → Space D) :=
  Orthonormal ℝ u ∧ Includes (centered l.certificate.p) u ∧
    TopCondition l.certificate.band u ∧ Consistent (forecastTests l.d l.certificate.p) u

def predK (l : ∀ i, Learned (U i) (X i) (A i) m)
    (v : ∀ i, S → X i) (i : I) :=
  {K : S → S → ℝ | ∃ u, validCols (l i) u ∧
    gram (readBack (l i).certificate.p u ∘ v i) = K}

theorem pred_cols_iff {B D H : Type} [Fintype B] [Fintype D] (l : Learned B D H m)
    (f : D → Vec m) :
    PredOptimal l.d l.certificate.p f ↔ validCols l (cols l.certificate.p f) := by
  rw [pred_optimal_iff l.d l.canonical l.certificate l.oracle l.slot,native_iff,
    white_cols l.certificate.pos,consistency_iff l.d l.certificate.pos,validCols,Includes]
  tauto

theorem pred_kernel (l : ∀ i, Learned (U i) (X i) (A i) m) (v : ∀ i, S → X i) (i : I) :
    ImageK (predTrained l v) i = predK l v i := by
  ext K
  constructor
  · rintro ⟨_,⟨f,h,rfl⟩,rfl⟩
    exact ⟨_,(pred_cols_iff _ _).mp h,by rw [readBack_realize (l i).certificate.pos]⟩
  rintro ⟨u,h,rfl⟩
  have e := (pred_cols_iff (l i) (readBack (l i).certificate.p u)).mpr
    (by rw [readBack_cols (l i).certificate.pos];exact h)
  exact ⟨_,⟨_,e,rfl⟩,rfl⟩

theorem pred_exists_iff (l : ∀ i, Learned (U i) (X i) (A i) m) (v : ∀ i, S → X i)
    (i : I) : (predTrained l v i).Nonempty ↔ ∃ u, validCols (l i) u := by
  constructor
  · rintro ⟨_,f,hf,rfl⟩
    exact ⟨_,(pred_cols_iff _ _).mp hf⟩
  rintro ⟨u,h⟩
  refine ⟨_,readBack (l i).certificate.p u,(pred_cols_iff _ _).mpr ?_,rfl⟩
  rw [readBack_cols (l i).certificate.pos]
  exact h

theorem pred_exact [Nontrivial I] (l : ∀ i, Learned (U i) (X i) (A i) m)
    (v : ∀ i, S → X i) :
    ((∀ i, (predTrained l v i).Nonempty) ∧ AllTuples (predTrained l v)) ↔
    (∀ i, ∃ u, validCols (l i) u) ∧ ∃ K, ∀ i, ∀ T ∈ predK l v i, T = K := by
  have e : (∀ i, (predTrained l v i).Nonempty) ↔ (∀ i, ∃ u, validCols (l i) u) :=
    forall_congr' (pred_exists_iff l v)
  rw [← e]
  refine and_congr_right fun h => ?_
  rw [independent_iff h]
  refine exists_congr fun K => ?_
  simp only [← pred_kernel,ImageK,Set.forall_mem_image]

variable [Fintype S]

theorem pred_approx (l : ∀ i, Learned (U i) (X i) (A i) m)
    (v : ∀ i, S → X i) (w : G → S → ℝ) (b : I → I → G → ℝ) :
    ((∀ i, (predTrained l v i).Nonempty) ∧
      ∀ u, (∀ i, u i ∈ predTrained l v i) → Fits w b u) ↔
    (∀ i, ∃ u, validCols (l i) u) ∧
      ∀ K, (∀ i, K i ∈ predK l v i) → BlockFits m w b K := by
  simp only [pred_exists_iff,all_block_iff,pred_kernel]

theorem pred_anchor (l : ∀ i, Learned (U i) (X i) (A i) m)
    (v : ∀ i, S → X i) (w : G → S → ℝ) (b : I → G → ℝ) (P : (S → Vec m) → Prop) :
    ((∀ i, (predTrained l v i).Nonempty) ∧ (∃ h, P h ∧
      ∀ i, ∀ f ∈ predTrained l v i, ∃ Q : Rotation m, ∀ g,
        ∑ s, w g s * ‖h s-Q (f s)‖^2 ≤ b i g)) ↔
    (∀ i, ∃ u, validCols (l i) u) ∧
      ∃ h, P h ∧ ∀ i, ∀ K ∈ predK l v i, ∃ x : S → Vec m, gram x = K ∧
        ∀ g, ∑ s, w g s * ‖h s-x s‖^2 ≤ b i g := by
  simp only [pred_exists_iff,anchor_iff,pred_kernel]

end
end Platonic
