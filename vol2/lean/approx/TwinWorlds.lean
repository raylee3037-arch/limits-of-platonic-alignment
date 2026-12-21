import Split
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Abel

/-! Two uniform finite worlds from a regular directed graph. An edge consists
of a start and a step index. The common world follows a three-cycle. The
triangle world takes three independent edges, exposing the opposite step. -/
namespace Approx
noncomputable section
open Align Finset Module
open scoped InnerProductSpace
open scoped BigOperators
open Function

variable {A D S U : Type}

structure Triple (S U : Type) where
  x : S → U
  y : S → U
  z : S → U

def cyclic (w : Triple S U) : Prop :=
  ∃ q : S ≃ S, (∀ s, w.x (q s) = w.y s) ∧ (∀ s, w.y (q s) = w.z s) ∧
    (∀ s, w.z (q s) = w.x s)

structure Tour (A D : Type) [AddCommGroup A] where
  step : D → A
  inj : Injective step
  turn : D → D
  period : ∀ t, turn (turn (turn t)) = t
  close : ∀ t, step t + step (turn t) + step (turn (turn t)) = 0

def cubePerm (q : S → S) (h : ∀ s, q (q (q s)) = s) : S ≃ S :=
  ⟨q,fun s => q (q s),h,h⟩

def third (U : Type) [Fintype U] [Nonempty U] (u v : U) : U :=
  have : NeZero (Fintype.card U) := ⟨Fintype.card_ne_zero⟩
  let e := Fintype.equivFin U
  e.symm (-(e u + e v))

theorem third_cycle [Fintype U] [Nonempty U] (u v : U) :
    third U v (third U u v) = u := by
  have : NeZero (Fintype.card U) := ⟨Fintype.card_ne_zero⟩
  apply (Fintype.equivFin U).injective
  simp only [third,Equiv.apply_symm_apply]
  abel

theorem third_cycle_rev [Fintype U] [Nonempty U] (u v : U) :
    third U (third U u v) u = v := by
  have : NeZero (Fintype.card U) := ⟨Fintype.card_ne_zero⟩
  apply (Fintype.equivFin U).injective
  simp only [third,Equiv.apply_symm_apply]
  abel

variable [AddCommGroup A] (L : Tour A D)

def nextEdge (t : Edge A D) : Edge A D := (t.1 + L.step t.2,L.turn t.2)

theorem next_cycle (t : Edge A D) : nextEdge L (nextEdge L (nextEdge L t)) = t := by
  apply Prod.ext
  · change t.1 + L.step t.2 + L.step (L.turn t.2) + L.step (L.turn (L.turn t.2)) = t.1
    rw [add_assoc,add_assoc,← add_assoc (L.step t.2),L.close,add_zero]
  · exact L.period t.2

def triangle : Triple (Records A D) (Mark A D) where
  x s := (s.1.1,(nextEdge L s.2.2).1,s.2.1.2)
  y s := (s.2.1.1,(nextEdge L s.1).1,s.2.2.2)
  z s := (s.2.2.1,(nextEdge L s.2.1).1,s.1.2)

theorem triangle_cyclic : cyclic (triangle L) :=
  ⟨cubePerm (fun s => (s.2.1,s.2.2,s.1)) (fun _ => rfl),
    fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

def changeRecord : Records A D ≃ Records A D where
  toFun s := (s.1, ((nextEdge L s.2.2).1,s.2.1.2), (s.2.1.1,s.2.2.2))
  invFun s := (s.1, (s.2.2.1,s.2.1.2), (s.2.1.1 - L.step s.2.2.2,s.2.2.2))
  left_inv := by intro s; simp [nextEdge]
  right_inv := by intro s; simp [nextEdge]

variable [Fintype A] [Fintype D] [Nonempty D]

def coherent : Triple (Records A D) (Mark A D) where
  x s := (s.1.1,s.2.1)
  y s := ((nextEdge L s.1).1,s.2.2)
  z s := ((nextEdge L (nextEdge L s.1)).1,third _ s.2.1 s.2.2)

theorem coherent_cyclic : cyclic (coherent L) := by
  let q (s : Records A D) := (nextEdge L s.1,s.2.2,third _ s.2.1 s.2.2)
  have h (s : Records A D) : q (q (q s)) = s := by
    simp only [q,next_cycle,third_cycle,third_cycle_rev]
  refine ⟨cubePerm q h,fun _ => rfl,fun _ => rfl,fun s => ?_⟩
  change ((nextEdge L (nextEdge L (nextEdge L s.1))).1,
    third _ s.2.2 (third _ s.2.1 s.2.2)) = _
  rw [next_cycle,third_cycle]
  rfl

theorem pair_relabel (s : Records A D) :
    (triangle L).x s = (coherent L).x (changeRecord L s) ∧
    flipMark ((triangle L).y s) = (coherent L).y (changeRecord L s) :=
  ⟨rfl,rfl⟩

theorem coherent_inj : Injective (fun s => ((coherent L).x s,(coherent L).y s)) := by
  rintro ⟨⟨a,t⟩,u,v⟩ ⟨⟨b,d⟩,p,q⟩ h
  simp only [coherent,nextEdge,Prod.mk.injEq] at h
  obtain ⟨⟨rfl,rfl⟩,h',rfl⟩ := h
  rw [L.inj (add_left_cancel h')]

theorem triangle_inj : Injective (fun s => ((triangle L).x s,(triangle L).y s)) := by
  intro s t h
  apply (changeRecord L).injective
  apply coherent_inj L
  exact congrArg (fun k : Mark A D × Mark A D => (k.1,flipMark k.2)) h

def allPairsInjective (w : Triple S U) : Prop :=
  Injective (fun s => (w.x s,w.y s)) ∧ Injective (fun s => (w.y s,w.z s)) ∧
    Injective (fun s => (w.z s,w.x s))

theorem cyclic_inj {w : Triple S U} (hw : cyclic w)
    (h : Injective (fun s => (w.x s,w.y s))) : allPairsInjective w := by
  obtain ⟨q,hx,hy,hz⟩ := hw
  refine ⟨h,fun s t e => q.injective (h ?_),fun s t e => q.injective (q.injective (h ?_))⟩
  · simpa only [hx,hy] using e
  · simpa only [hx,hy,hz] using e

end
end Approx
