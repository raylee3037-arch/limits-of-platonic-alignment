import Routes
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.Fin

namespace Suspension
open Function Finset
noncomputable section

/-! The high group can be any additive group. The carry is a fixed
nonzero displacement. Every suffix digit is physically attainable. -/
variable {G : Type} [AddGroup G] {L : ℕ}

def readPort (delta : G) (x : G × Fin L) (v : Fin L) : G :=
  if L ≤ x.2.val + v.val then x.1 + delta else x.1

theorem no_carry (x : G × Fin L) : readPort 0 x = fun _ => x.1 := by
  funext v
  simp [readPort]

theorem zero_suffix (delta : G) (x : G × Fin L) (hl : 0 < L) :
    readPort delta x ⟨0,hl⟩ = x.1 := by
  simp [readPort,not_le.mpr x.2.isLt]

theorem carry_injective (hl : 0 < L) {delta : G} (h : delta ≠ 0) :
    Injective (readPort delta (L:=L)) := by
  have strict (a : G) (u v : Fin L) (e : readPort delta (a,u) = readPort delta (a,v))
      (lt : u.val < v.val) : False := by
    let w : Fin L := ⟨L-v.val,by omega⟩
    have l : u.val+w.val < L := by dsimp [w];omega
    have r : L ≤ v.val+w.val := by dsimp [w];omega
    have z := congrFun e w
    simp only [readPort,ite_eq_right (not_le.mpr l),ite_eq_left r] at z
    exact h (add_left_cancel (z.symm.trans (add_zero a).symm))
  rintro ⟨a,u⟩ ⟨b,v⟩ e
  have g : a=b := by
    have z := congrFun e ⟨0,hl⟩
    rwa [zero_suffix,zero_suffix] at z
  subst b
  have k : u=v := by
    rcases lt_trichotomy u.val v.val with l|l|l
    · exact False.elim (strict a u v e l)
    · exact Fin.ext l
    · exact False.elim (strict a v u e.symm l)
  rw [k]

theorem exact_flat_iff (hl : 0 < L) {W : Type} (code : G × Fin L → W) :
    (∃ next : W → Fin L → G, ∀ x y, next (code x) y = readPort 0 x y) ↔
    Supplies code Prod.fst := by
  rw [continuation_iff]
  constructor
  · intro h a b e
    have z := congrFun (h a b e) ⟨0,hl⟩
    rwa [zero_suffix,zero_suffix] at z
  · intro h a b e
    rw [no_carry,no_carry,h a b e]

theorem exact_carry_iff (hl : 0 < L) {W : Type} (code : G × Fin L → W)
    {delta : G} (h : delta ≠ 0) :
    (∃ next : W → Fin L → G, ∀ x y, next (code x) y = readPort delta x y) ↔
    Injective code := by
  rw [continuation_iff]
  exact ⟨fun r _ _ eq => carry_injective hl h (r _ _ eq),
    fun j _ _ eq => congrArg _ (j eq)⟩

variable {E B : Type} [Fintype E] [Fintype B]
theorem carry_states [Fintype G] (hl : 0 < L) {delta : G} (h : delta ≠ 0)
    (r : ExactRoute (readPort delta (L:=L)) E B) :
    Fintype.card G * L ≤ Fintype.card E * Fintype.card B := by
  simpa only [Fintype.card_prod,Fintype.card_fin] using route_capacity r (carry_injective hl h)

theorem flat_states [Fintype G] (hl : 0 < L)
    (r : ExactRoute (readPort (0:G) (L:=L)) E B) :
    Fintype.card G ≤ Fintype.card E * Fintype.card B := by
  choose p hp using r.total
  let f := fun a : G => p (a,⟨0,hl⟩)
  have j : Injective f := by
    intro a b e
    have v := r.correct (a,⟨0,hl⟩) (f a) (hp _) ⟨0,hl⟩
    rw [zero_suffix,e] at v
    have w := r.correct (b,⟨0,hl⟩) (f b) (hp _) ⟨0,hl⟩
    rw [zero_suffix] at w
    exact v.symm.trans w
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective f j

/-- A code with no unused messages reaches the tight raw capacity. -/
def perfectRoute {X Y D E B : Type} (answer : X → Y → D) (a : X ≃ E × B) :
    ExactRoute answer E B where
  live x z := a x = z
  total x := ⟨a x,rfl⟩
  decode z := answer (a.symm z)
  correct x z h := by subst z;simp

end
end Suspension
