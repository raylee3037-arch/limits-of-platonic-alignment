import Mathlib.Analysis.Complex.Isometry
import Mathlib.Tactic.Abel

/-! Partial row measurements in the real Euclidean plane. The actual
local gauges are arbitrary real orthogonal maps, not only rotations. -/
namespace Relations
noncomputable section
open Complex
abbrev OPlane := ℂ ≃ₗᵢ[ℝ] ℂ

def orientCircle (b : Bool) (u : Circle) := if b then u⁻¹ else u
def planeMap (b : Bool) (u : Circle) : OPlane :=
  if b then conjLIE.trans (rotation u) else rotation u

theorem orientation_available (Q : OPlane) :
    ∃ b u, Q=planeMap b u := by
  obtain ⟨a,h|h⟩ := linear_isometry_complex Q
  · exact ⟨false,a,h⟩
  · exact ⟨true,a,h⟩

theorem on_unit (b : Bool) (u z : Circle) :
    planeMap b u z = ((u * orientCircle b z : Circle) : ℂ) := by
  cases b <;> simp only [planeMap,orientCircle,Bool.false_eq_true,↓reduceIte,
    LinearIsometryEquiv.trans_apply,Circle.coe_mul,Circle.coe_inv_eq_conj,rotation_apply]
  rfl

theorem fixed_orientation {b c : Bool} {u v : Circle}
    (h : planeMap b u=planeMap c v) : b=c := by
  cases b <;> cases c
  · rfl
  · exfalso
    have bad : rotation ((v)⁻¹*u)=conjLIE := by
      apply LinearIsometryEquiv.ext
      intro z
      change rotation u = conjLIE.trans (rotation v) at h
      rw [map_mul]
      change rotation v⁻¹ (rotation u z)=conjLIE z
      rw [h,LinearIsometryEquiv.trans_apply,← rotation_symm]
      exact LinearIsometryEquiv.symm_apply_apply _ _
    exact rotation_ne_conjLIE _ bad
  · exfalso
    have bad : rotation ((u)⁻¹*v)=conjLIE := by
      apply LinearIsometryEquiv.ext
      intro z
      change conjLIE.trans (rotation u)=rotation v at h
      rw [map_mul]
      change rotation u⁻¹ (rotation v z)=conjLIE z
      rw [← h,LinearIsometryEquiv.trans_apply,← rotation_symm]
      exact LinearIsometryEquiv.symm_apply_apply _ _
    exact rotation_ne_conjLIE _ bad
  · rfl

def stepRatio (b c : Bool) (z : Circle) := orientCircle b z/orientCircle c z

theorem one_line {b c : Bool} {u v z : Circle} :
    planeMap b u z=planeMap c v z ↔ v=u*stepRatio b c z := by
  rw [on_unit,on_unit,Circle.coe_inj,stepRatio,← mul_div_assoc]
  constructor <;> intro h <;> rw [h] <;> simp

theorem one_orientation (b : Bool) (z : Circle) : stepRatio b b z=1 := by simp [stepRatio]

end
end Relations
