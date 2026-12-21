import Compression
import Moments
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Finite criterion in Gram-factor coordinates. J synthesises recorded
features in an orthonormal basis of centered functions. On the source leg
one can retain raw coordinates and use L = K J. The score is arbitrary,
including gain floors, relative cross-talk, and event MSE constraints. -/
namespace Recall
noncomputable section
open Matrix
variable {A B C M R I N : Type} [Fintype A] [Fintype B] [Fintype C]
  [Fintype M] [Fintype R] [Fintype I] [Fintype N] [DecidableEq I]

theorem gram_image (L : Matrix A R ℝ) :
    LinearMap.range (L*Lᵀ).mulVecLin = LinearMap.range L.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [mulVecLin_mul]
    intro x hx
    obtain ⟨v,rfl⟩ := hx
    exact ⟨Lᵀ.mulVecLin v, rfl⟩
  · exact rank_self_mul_transpose L

omit [DecidableEq I] [Fintype I] in
theorem solve_gram (L : Matrix A R ℝ) (F : Matrix R I ℝ) :
    ∃ D : Matrix A I ℝ, (L*Lᵀ)*D = L*F := by
  have step (i : I) : ∃ v : A → ℝ, (L*Lᵀ).mulVecLin v = L.mulVecLin (F.col i) := by
    change L.mulVecLin (F.col i) ∈ LinearMap.range (L*Lᵀ).mulVecLin
    rw [gram_image]
    exact ⟨F.col i,rfl⟩
  choose d hd using step
  refine ⟨Matrix.of (fun a i => d i a), ?_⟩
  ext a i
  exact congrFun (hd i) a

/-- An explicit orthonormal synthesis for the null space. -/
structure SlackBasis (L : Matrix A R ℝ) (U : Matrix R N ℝ) : Prop where
  vanish : L*U=0
  iso : ∀ V : Matrix N I ℝ, (U*V)ᵀ*(U*V) = Vᵀ*V
  span : ∀ W : Matrix R I ℝ, L*W=0 → ∃ V : Matrix N I ℝ, U*V=W

omit [Fintype A] [Fintype I] [DecidableEq I] in
theorem orthogonal_slack [DecidableEq N] (L : Matrix A R ℝ) (U : Matrix R N ℝ)
    (zero : L*U=0) (ortho : Uᵀ*U=1)
    (complete : ∀ W : Matrix R I ℝ, L*W=0 → U*(Uᵀ*W)=W) :
    SlackBasis (I:=I) L U := by
  refine ⟨zero,?_,fun W n => ⟨Uᵀ*W,complete W n⟩⟩
  intro V
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ U V,ortho,Matrix.one_mul]

omit [Fintype I] in
theorem factor_test (L : Matrix A R ℝ) (U : Matrix R N ℝ)
    (basis : SlackBasis (I:=I) L U) (X : Matrix A I ℝ) :
    (∃ F : Matrix R I ℝ, L*F=X ∧ Fᵀ*F=1) ↔
    ∃ (D : Matrix A I ℝ) (V : Matrix N I ℝ), (L*Lᵀ)*D=X ∧ Vᵀ*V=1-Dᵀ*X := by
  constructor
  · rintro ⟨F,rfl,white⟩
    obtain ⟨D,eq⟩ := solve_gram L F
    obtain ⟨W,w,e⟩ := (white_lift_iff L (L*F) D eq).1 ⟨F,rfl,white⟩
    obtain ⟨V,rfl⟩ := basis.span W w
    exact ⟨D,V,eq,(basis.iso V).symm.trans e⟩
  · rintro ⟨D,V,eq,e⟩
    apply (white_lift_iff L X D eq).2
    exact ⟨U*V,by rw [← Matrix.mul_assoc,basis.vanish,Matrix.zero_mul],
      (basis.iso V).trans e⟩

def momentsOf (P : A → B → C → ℝ) (F : Matrix A I ℝ)
    (g : I → B → ℝ) (h : I → C → ℝ) (i j k : I) := tri P (F.col i) (g j) (h k)

omit [Fintype I] [DecidableEq I] in
theorem written_frame (P : A → B → C → ℝ) (K : Matrix A M ℝ)
    (J : Matrix M R ℝ) (F : Matrix R I ℝ) (g : I → B → ℝ) (h : I → C → ℝ) :
    momentsOf (induced P K) (J*F) g h = momentsOf P ((K*J)*F) g h := by
  rw [Matrix.mul_assoc]
  funext i j k
  exact moment_after_writing P K ((J*F).col i) (g j) (h k)

omit [Fintype I] in
theorem joint_test (P : A → B → C → ℝ) (K : Matrix A M ℝ)
    (J : Matrix M R ℝ) (U : Matrix R N ℝ)
    (basis : SlackBasis (I:=I) (K*J) U)
    (g : I → B → ℝ) (h : I → C → ℝ) (accept : (I → I → I → ℝ) → Prop) :
    (∃ F : Matrix R I ℝ, Fᵀ*F=1 ∧ accept (momentsOf (induced P K) (J*F) g h)) ↔
    ∃ (X D : Matrix A I ℝ) (V : Matrix N I ℝ),
      ((K*J)*(K*J)ᵀ)*D=X ∧ Vᵀ*V=1-Dᵀ*X ∧ accept (momentsOf P X g h) := by
  constructor
  · rintro ⟨F,w,ok⟩
    obtain ⟨D,V,e,z⟩ := (factor_test _ _ basis ((K*J)*F)).1 ⟨F,rfl,w⟩
    rw [written_frame] at ok
    exact ⟨_,D,V,e,z,ok⟩
  · rintro ⟨X,D,V,e,z,ok⟩
    obtain ⟨F,r,w⟩ := (factor_test _ _ basis X).2 ⟨D,V,e,z⟩
    exact ⟨F,w,by rw [written_frame,r]; exact ok⟩

end
end Recall
