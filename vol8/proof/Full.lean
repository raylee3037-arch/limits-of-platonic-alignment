import Posterior

/-! For a complete family of conditional contrasts the posterior
price collapses to a fiber cardinality. A record observed in every
context must be constant in law along the equivalence closure. -/
namespace Relations
noncomputable section
open Finset
open scoped Classical

variable {X Y I A B C : Type} [Fintype X] [Fintype Y]
  {p : X → ℝ} {k : Y → X → ℝ} {now : X → A} {b : ℕ}

def tests (p : X → ℝ) (now : X → A) (z : X × X) (x : X) :=
  if now z.1=now z.2 then
    (if x=z.1 then (p z.1)⁻¹ else 0) - (if x=z.2 then (p z.2)⁻¹ else 0)
  else 0

def Only (now : X → A) (k : Y → X → ℝ) :=
  ∀ y x z, now x=now z → k y x=k y z

omit [Fintype Y] in
theorem full_iff (hp : ∀ x, 0 < p x) :
    Neutral (tests p now) (joint p k) ↔ Only now k := by
  have e (y : Y) (x z : X) (h : now x=now z) :
      ∑ t, joint p k y t * tests p now (x,z) t=k y x-k y z := by
    simp only [tests,h,↓reduceIte,mul_sub,sum_sub_distrib,mul_ite,mul_zero,
      sum_ite_eq',mem_univ,joint]
    have hx := hp x
    have hz := hp z
    field_simp
  constructor
  · intro g y x z h
    exact sub_eq_zero.mp ((e y x z h).symm.trans (g y (x,z)))
  · rintro h y ⟨x,z⟩
    by_cases u : now x=now z
    · rw [e y x z u,h y x z u,sub_self]
    · simp [tests,u]

def MaxCell (now : X → A) (b : ℕ) :=
  ∀ i, Fintype.card {x // now x=i} ≤ b

theorem exact_capacity (hp : ∀ x, 0 < p x) (w : WriteLaw p k)
    (h : Only now k) (s : Slots (joint p k) b) : MaxCell now b := by
  intro i
  by_cases hh : ∃ z, now z=i
  · obtain ⟨z,rfl⟩ := hh
    have ex : ∃ y, 0 < k y z := by
      by_contra! e
      have := sum_nonpos (s:=univ) fun y _ => e y
      rw [w.rows] at this
      norm_num at this
    obtain ⟨y,hy⟩ := ex
    have emb : {x // now x=now z} ↪ Cell (joint p k) y :=
      { toFun := fun x => ⟨x.val,mul_pos (hp _) (by rw [h y _ _ x.property];exact hy)⟩
        inj' := fun _ _ he => Subtype.ext (congrArg (fun t : Cell (joint p k) y => t.val) he) }
    exact (Fintype.card_le_of_embedding emb).trans (s y)
  · have : IsEmpty {x // now x = i} := ⟨fun x => hh ⟨_,x.property⟩⟩
    simp

def direct (now : X → A) (i : A) (x : X) : ℝ := if now x=i then 1 else 0

variable [Fintype A]
theorem direct_law (hp : ∀ x, 0 < p x) (cover : Function.Surjective now) :
    WriteLaw p (direct now) ∧ Reads now (joint p (direct now)) ∧ Only now (direct now) ∧
      (MaxCell now b ↔ Slots (joint p (direct now)) b) := by
  have positive (y x) : 0<joint p (direct now) y x ↔ now x=y := by
    by_cases hx : now x=y <;> simp [joint,direct,hx,hp]
  have nn (y x) : 0 ≤ direct now y x := by unfold direct;split <;> norm_num
  refine ⟨⟨nn,fun x => by simp [direct],?_⟩,⟨id,fun y x h => ((positive _ _).mp h).symm⟩,
    fun y x z h => by simp [direct,h],?_⟩
  · intro y
    obtain ⟨x,hx⟩ := cover y
    exact ((positive y x).mpr hx).trans_le (single_le_sum
      (f:=joint p (direct now) y) (fun z _ => mul_nonneg (hp z).le (nn y z)) (mem_univ x))
  · have e (i : A) : {x // now x=i} ≃ Cell (joint p (direct now)) i :=
      { toFun := fun x => ⟨x.val,(positive i _).mpr x.property⟩
        invFun := fun x => ⟨x.val,(positive i _).mp x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact forall_congr' fun i => by rw [Fintype.card_congr (e i)]

theorem full_price (p : X → ℝ) (hp : ∀ x, 0 < p x)
    (cover : Function.Surjective now) (ask : X → I → B) (sep : Function.Injective ask) :
    (∃ k : A → X → ℝ, WriteLaw p k ∧ Reads now (joint p k) ∧
      Neutral (tests p now) (joint p k) ∧ Later ask (joint p k) b) ↔ MaxCell now b := by
  constructor
  · rintro ⟨k,w,_,n,r⟩
    exact exact_capacity hp w ((full_iff hp).mp n) ((later_iff ask sep (occurs_of_sum w.live)).mp r)
  · intro e
    obtain ⟨w,r,o,s⟩ := direct_law (b:=b) hp cover
    exact ⟨_,w,r,(full_iff hp).mpr o,(later_iff ask sep (occurs_of_sum w.live)).mpr (s.mp e)⟩

def Chain (f : C → X → A) := Relation.EqvGen (fun x z => ∃ c, f c x=f c z)

omit [Fintype A] [Fintype Y] in
theorem persistent_iff (hp : ∀ x, 0 < p x) (f : C → X → A) (g : X → B)
    (components : ∀ x z, g x=g z ↔ Chain f x z) :
    (∀ c, Neutral (tests p (f c)) (joint p k)) ↔ Only g k := by
  simp only [full_iff hp]
  constructor
  · intro ok y x z e
    have hz := (components _ _).mp e
    clear e
    induction hz with
    | rel x z h => obtain ⟨c,hc⟩ := h; exact ok c y x z hc
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro ok c y x z h
    exact ok y x z ((components _ _).mpr (Relation.EqvGen.rel _ _ ⟨c,h⟩))

end
end Relations
