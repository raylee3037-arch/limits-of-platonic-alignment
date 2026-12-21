import Pattern

/-! Sufficiency using a common three-payload set. The rows may
have different available pairs inside it. -/
namespace Suspension
noncomputable section
open Finset
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]

def HasTriangle (allowed : I → J → Prop) :=
  ∃ x y z, y≠x ∧ z≠x ∧ z≠y ∧ ∀ r,
    (allowed r x ∧ allowed r y) ∨ (allowed r x ∧ allowed r z) ∨ (allowed r y ∧ allowed r z)

theorem quarter_iff [Nonempty I] [Nonempty J] (allowed : I → J → Prop)
    (missing : ∀ j, ∃ i, ¬allowed i j) :
    (∃ a : I → J → ℝ, Rows a ∧ (∀ i j, 0<a i j → allowed i j) ∧ Quarter a) ↔
      HasTriangle allowed := by
  constructor
  · rintro ⟨a,h,s,q⟩
    obtain ⟨x,y,z,nx,ny,nz,t⟩ := triangle_necessary h q
    refine ⟨x,y,z,nx,ny,nz,fun i => ?_⟩
    rcases t i with h|h|h
    · exact Or.inl ⟨s _ _ h.1,s _ _ h.2⟩
    · exact Or.inr (Or.inl ⟨s _ _ h.1,s _ _ h.2⟩)
    exact Or.inr (Or.inr ⟨s _ _ h.1,s _ _ h.2⟩)
  rintro ⟨x,y,z,nx,ny,nz,r⟩
  have pair (i) : ∃ a b, a≠b ∧ allowed i a ∧ allowed i b ∧
      ((a=x ∧ b=y) ∨ (a=x ∧ b=z) ∨ (a=y ∧ b=z)) := by
    rcases r i with t|t|t
    · exact ⟨x,y,nx.symm,t.1,t.2,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨x,z,ny.symm,t.1,t.2,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    exact ⟨y,z,nz.symm,t.1,t.2,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
  choose a b p using pair
  let f := fun i j => (if j=a i then (1/2:ℝ) else 0) + if j=b i then 1/2 else 0
  have nn (i j) : 0≤f i j := by unfold f;split_ifs <;> norm_num
  have s (i j) : 0<f i j → allowed i j := by
    by_cases u : j=a i
    · rw [u];exact fun _ => (p i).2.1
    by_cases v : j=b i
    · rw [v];exact fun _ => (p i).2.2.1
    simp [f,u,v]
  refine ⟨f,⟨nn,?_,?_⟩,s,?_⟩
  · intro i
    simp [f,sum_add_distrib]
    norm_num
  · intro j
    obtain ⟨i,h⟩ := missing j
    exact ⟨i,le_antisymm (not_lt.mp (fun e => h (s i j e))) (nn _ _)⟩
  intro i k _
  have t : ∃ j, (j=a i ∨ j=b i) ∧ (j=a k ∨ j=b k) := by
    have t1 := (p i).2.2.2
    have t2 := (p k).2.2.2
    rcases t1 with h|h|h <;> rcases t2 with l|l|l
    · exact ⟨x,Or.inl h.1.symm,Or.inl l.1.symm⟩
    · exact ⟨x,Or.inl h.1.symm,Or.inl l.1.symm⟩
    · exact ⟨y,Or.inr h.2.symm,Or.inl l.1.symm⟩
    · exact ⟨x,Or.inl h.1.symm,Or.inl l.1.symm⟩
    · exact ⟨x,Or.inl h.1.symm,Or.inl l.1.symm⟩
    · exact ⟨z,Or.inr h.2.symm,Or.inr l.2.symm⟩
    · exact ⟨y,Or.inl h.1.symm,Or.inr l.2.symm⟩
    · exact ⟨z,Or.inr h.2.symm,Or.inr l.2.symm⟩
    · exact ⟨z,Or.inr h.2.symm,Or.inr l.2.symm⟩
  obtain ⟨j,u,v⟩ := t
  have h (r) (hr : j=a r ∨ j=b r) : f r j=1/2 := by
    rcases hr with e|e
    · simp [f,e,(p r).1]
    simp [f,e,(p r).1.symm]
  have lower := single_le_sum (s:=univ) (f:=fun j => f i j*f k j)
    (fun a _ => mul_nonneg (nn _ _) (nn _ _)) (mem_univ j)
  rw [h i u,h k v] at lower
  linarith

end
end Suspension
