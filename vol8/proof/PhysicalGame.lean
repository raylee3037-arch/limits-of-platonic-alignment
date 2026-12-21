import ObjectPairs

/-! Construct a game from labels and finite records. The diagonal frame
comes from the joint law of the two labels. No paired record map or
choice of singular vectors is required as additional input. -/
namespace Relations
noncomputable section
open Finset Align Approx Module Function
open scoped InnerProductSpace Classical

variable {Ω X Y A B : Type} [Fintype Ω] [Fintype A] [Fintype B] {p : Ω → ℝ}
    {x : Ω → X} {y : Ω → Y} {l : Ω → A} {r : Ω → B} {m : ℕ} {a b : ℝ}

structure Sample (p : Ω → ℝ) (x : Ω → X) (y : Ω → Y)
    (l : Ω → A) (r : Ω → B) (m : ℕ) (a b : ℝ) : Prop where
  hp : ∀ i, 0 < p i
  one : ∑ i, p i=1
  hl : Surjective l
  hr : Surjective r
  sl : Fintype.card A=m+1
  sr : Fintype.card B=m+1
  first : FactorsThrough l x
  second : FactorsThrough r y
  ha : 0<a
  hb : 0<b
  ab : a+b=1

structure Drawn (l : Ω → A) (r : Ω → B) (a b : ℝ)
    (q : Game (view p x) (view p y) m) : Prop where
  left : FactorsThrough (signal q.u) l
  right : FactorsThrough (signal q.v) r
  K : q.K=linked p x y
  L : q.L=linked p y x
  localWeight : q.a=a
  switchWeight : q.b=b
  sv : q.s=cosines (view p l) (view p r) m

omit [Fintype A] in
theorem class_frame {u : Frame (Space Ω) m}
    (e : Submodule.span ℝ (Set.range u)=view p l) (f : FactorsThrough l x)
    (h : Orthonormal ℝ u) :
    ∃ w : Frame (view p x) m, Orthonormal ℝ w ∧ FactorsThrough (signal w) l ∧
      ∀ i, (w i).val=u i := by
  have hu (i) : u i ∈ view p l := by
    rw [← e]
    exact Submodule.subset_span (Set.mem_range_self i)
  let w (i : Fin m) : view p x :=
    ⟨u i,(hu i).1,fun _ _ he => (hu i).2 (f he)⟩
  refine ⟨w,?_,?_,fun i => rfl⟩
  · rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp h
  · intro s t hst
    exact funext fun j => (hu j).2 hst

theorem joint_sample_game [Nonempty Ω] (h : Sample p x y l r m a b) :
    ∃ q : Game (view p x) (view p y) m, Drawn l r a b q := by
  have dl : finrank ℝ (view p l)=m := Nat.add_right_cancel ((dim_view h.hp h.hl).trans h.sl)
  have dr : finrank ℝ (view p r)=m := Nat.add_right_cancel ((dim_view h.hp h.hr).trans h.sr)
  obtain ⟨u,v,eu,ev,ok⟩ := principal_frames _ _ dl dr
  obtain ⟨f,hf,e,fv⟩ := class_frame eu h.first ok.left
  obtain ⟨g,hg,d,gv⟩ := class_frame ev h.second ok.right
  have angle i j : ⟪f i,linked p x y (g j)⟫_ℝ =
      if i=j then cosines (view p l) (view p r) m i else 0 := by
    rw [real_inner_comm,linked_inner,real_inner_comm,fv,gv,ok.cross]
  let q : Game (view p x) (view p y) m :=
    ⟨f,g,linked p x y,linked p y x,a,b,_,hf,hg,linked_dual _ _ _,angle,h.ha,h.hb,ok.nonneg⟩
  exact ⟨q,e,d,rfl,rfl,rfl,rfl,rfl⟩

end
end Relations
