import Direction

/-! On any reachable measurement graph a sign pattern is implementable
iff products agree on paths to the same vertex. -/
namespace Relations
noncomputable section
variable {V : Type}

abbrev Lines (V : Type) := V → V → Circle → Prop
inductive PathValue (A : Lines V) (b : V → Bool) (root : V) : V → Circle → Prop where
  | initial : PathValue A b root root 1
  | next {i j : V} {a z : Circle} : PathValue A b root i a → A i j z →
      PathValue A b root j (a*stepRatio (b i) (b j) z)

def Reach (A : Lines V) (r : V) := ∀ b v, ∃ u, PathValue A b r v u
def PathOK (A : Lines V) (b : V → Bool) (r : V) :=
  ∀ i u v, PathValue A b r i u → PathValue A b r i v → u=v
def Measure (A : Lines V) (F : V → OPlane) :=
  ∀ i j z, A i j z → F i z=F j z
def RigidPlane (A : Lines V) (r : V) := ∀ F, Measure A F → ∀ i, F i=F r

variable {A : Lines V} {r : V} {b : V → Bool} {u : V → Circle}

theorem transport_paths (good : Measure A (fun i => planeMap (b i) (u i)))
    {j : V} {v : Circle} (h : PathValue A b r j v) : u j=u r*v := by
  induction h with
  | initial => exact (mul_one _).symm
  | next h k ih => rw [one_line.mp (good _ _ _ k),ih,mul_assoc]

theorem path_criterion (p : Reach A r) :
    (∃ f : V → Circle, Measure A (fun i => planeMap (b i) (f i))) ↔ PathOK A b r := by
  constructor
  · rintro ⟨f,h⟩ i w v a d
    exact mul_left_cancel ((transport_paths h a).symm.trans (transport_paths h d))
  · intro h
    choose f hf using p b
    exact ⟨f,fun i j z e => one_line.mpr (h j _ _ (hf j) ((hf i).next e))⟩

theorem all_constant (h : ∀ i, b i=b r)
    {j : V} {v : Circle} (e : PathValue A b r j v) : v=1 := by
  induction e with
  | initial => rfl
  | @next i j _ _ _ _ ih => rw [ih,h i,h j,one_orientation,mul_one]

theorem o2_global_iff (p : Reach A r) :
    RigidPlane A r ↔ ∀ s, PathOK A s r → ∀ i, s i=s r := by
  constructor
  · intro h s k i
    obtain ⟨f,hf⟩ := (path_criterion p).mpr k
    exact fixed_orientation (h _ hf i)
  · intro h F good
    choose s f hf using (fun i => orientation_available (F i))
    have law : Measure A (fun i => planeMap (s i) (f i)) := by
      intro i j z e
      simpa only [hf] using good i j z e
    have const := h s ((path_criterion p).mp ⟨f,law⟩)
    intro i
    obtain ⟨v,e⟩ := p s i
    rw [hf,hf,const i,transport_paths law e,all_constant const e,mul_one]

end
end Relations
