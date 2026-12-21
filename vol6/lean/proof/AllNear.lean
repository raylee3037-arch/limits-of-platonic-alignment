import StableOrbit
/-! Independent near-minimizers and one rotation for the entire event set. -/
namespace Stable
noncomputable section
open Align Platonic Set
open scoped Classical InnerProductSpace
variable {I S : Type} [Fintype S] {m : ℕ}

def concord (S : Type) (m : ℕ) :=
  {p : (S → Vec m) × (S → Vec m) | gram p.1 = gram p.2}

theorem concord_closed (S : Type) [Fintype S] (m : ℕ) : IsClosed (concord S m) := by
  have h : concord S m = ⋂ s, ⋂ t, {p : (S → Vec m) × (S → Vec m) |
      ⟪p.1 s,p.1 t⟫_ℝ = ⟪p.2 s,p.2 t⟫_ℝ} := by
    ext p
    simp only [concord,mem_ofPred_eq,mem_iInter,funext_iff,gram]
  rw [h]
  refine isClosed_iInter fun s => isClosed_iInter fun t => isClosed_eq ?_ ?_
  · exact ((continuous_apply s).comp continuous_fst).inner ((continuous_apply t).comp continuous_fst)
  exact ((continuous_apply s).comp continuous_snd).inner ((continuous_apply t).comp continuous_snd)

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]

def Possible (A : Model X S m) (δ : ℝ) :=
  A.out '' {x | x ∈ A.D ∧ A.excess x < δ}

def NearPair (A : Model X S m) (B : Model Z S m) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
  ∀ F ∈ Possible A δ, ∀ G ∈ Possible B δ, ∃ Q : Rotation m, dist F (Q ∘ G) < ε

def pairDist (F G : S → Vec m) := Metric.infDist (F,G) (concord S m)

theorem pd_close {F G : S → Vec m} {ε : ℝ} (he : 0 < ε)
    (h : ∃ Q : Rotation m, dist F (Q ∘ G) < ε) : pairDist F G < ε := by
  obtain ⟨Q,hq⟩ := h
  have mem : (Q ∘ G,G) ∈ concord S m :=
    rotated_gram (f := Q ∘ G) (g := G) ⟨Q,fun _ => rfl⟩
  apply lt_of_le_of_lt (Metric.infDist_le_dist_of_mem (x := (F,G)) mem)
  rw [Prod.dist_eq]
  exact max_lt hq ((dist_self _).trans_lt he)

theorem pd_zero {F G : S → Vec m} (h : pairDist F G ≤ 0) : Rotates F G := by
  have n : (concord S m).Nonempty := ⟨(F,F),rfl⟩
  have eq : Metric.infDist (F,G) (concord S m) = 0 := le_antisymm h Metric.infDist_nonneg
  have t : (F,G) ∈ concord S m := ((concord_closed S m).mem_iff_infDist_zero n).mpr eq
  exact gram_rotation (show gram F = gram G from t)

theorem pd_cont (A : Model X S m) (B : Model Z S m) :
    Continuous (fun t : X × Z => pairDist (A.out t.1) (B.out t.2)) := by
  have g : Continuous (fun t : X × Z => (A.out t.1,B.out t.2)) :=
    (A.output.comp continuous_fst).prodMk (B.output.comp continuous_snd)
  exact (Metric.continuous_infDist_pt (concord S m)).comp g

theorem pd_small (A : Model X S m) (B : Model Z S m) (ok : NearPair A B) :
    Small (A.D ×ˢ B.D) (fun t => A.excess t.1 + B.excess t.2)
      (fun t => pairDist (A.out t.1) (B.out t.2)) := by
  intro ε he
  obtain ⟨δ,hd,v⟩ := ok ε he
  refine ⟨δ,hd,?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy⟩ h
  change A.excess x + B.excess y < δ at h
  have a : A.out x ∈ Possible A δ :=
    ⟨x,⟨hx,lt_of_le_of_lt (le_add_of_nonneg_right (B.nn y hy)) h⟩,rfl⟩
  have b : B.out y ∈ Possible B δ :=
    ⟨y,⟨hy,lt_of_le_of_lt (le_add_of_nonneg_left (A.nn x hx)) h⟩,rfl⟩
  exact pd_close he (v (A.out x) a (B.out y) b)

theorem nearPair_limit (A : Model X S m) (B : Model Z S m) (ok : NearPair A B) :
    ∀ F ∈ copies A, ∀ G ∈ copies B, Rotates F G := by
  have ce : Continuous (fun t : X × Z => A.excess t.1+B.excess t.2) :=
    (A.score.comp continuous_fst).add (B.score.comp continuous_snd)
  rintro _ ⟨x,⟨hx,h0⟩,rfl⟩ _ ⟨y,⟨hy,h1⟩,rfl⟩
  have z : (x,y) ∈ ZeroSet (A.D ×ˢ B.D) (fun t => A.excess t.1+B.excess t.2) := by
    rw [ZeroSet,closure_prod_eq]
    refine ⟨⟨hx,hy⟩,?_⟩
    change A.excess x = 0 at h0
    change B.excess y = 0 at h1
    change A.excess x + B.excess y = 0
    rw [h0,h1,add_zero]
  exact pd_zero (small_necessary ce (pd_cont A B) (pd_small A B ok) (x,y) z)

theorem match_close {F G H : S → Vec m} {ε : ℝ} (he : 0 < ε)
    {P Q : Rotation m} (hf : dist F (P ∘ H) < ε/2) (hg : dist G (Q ∘ H) < ε/2) :
    ∃ R : Rotation m, dist F (R ∘ G) < ε := by
  have hp := half_pos he
  refine ⟨Q.symm.trans P,(dist_pi_lt_iff he).mpr fun s => ?_⟩
  have eq : dist (P (H s)) ((Q.symm.trans P) (G s)) = dist (G s) (Q (H s)) := by
    change dist (P (H s)) (P (Q.symm (G s))) = _
    rw [P.dist_map,dist_comm,← Q.dist_map (Q.symm (G s)) (H s),Q.apply_symm_apply]
  apply lt_of_le_of_lt (dist_triangle _ (P (H s)) _)
  have b := add_lt_add ((dist_pi_lt_iff hp).mp hf s) ((dist_pi_lt_iff hp).mp hg s)
  rw [add_halves] at b
  rw [Function.comp_apply,eq]
  exact b

variable {Y : I → Type} [∀ i, TopologicalSpace (Y i)]

def AllNear (A : ∀ i, Model (Y i) S m) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
  ∀ f : I → S → Vec m, (∀ i, f i ∈ Possible (A i) δ) →
    ∃ H : S → Vec m, ∀ i, ∃ Q : Rotation m, dist (f i) (Q ∘ H) < ε

theorem allNear_pair (A : ∀ i, Model (Y i) S m) (ok : AllNear A)
    (i j : I) (hij : i ≠ j) : NearPair (A i) (A j) := by
  intro ε he
  obtain ⟨δ,hd,v⟩ := ok _ (half_pos he)
  refine ⟨δ,hd,?_⟩
  intro F hf G hg
  have feas : ∀ k, (Possible (A k) δ).Nonempty := by
    intro k
    obtain ⟨x,hx,low⟩ := (A k).low δ hd
    exact ⟨_,x,⟨hx,low⟩,rfl⟩
  choose a ha using feas
  let r := fun k => if k=i then F else if k=j then G else a k
  have hr : ∀ k, r k ∈ Possible (A k) δ := by
    intro k
    dsimp [r]
    split
    · subst k;exact hf
    split
    · subst k;exact hg
    exact ha k
  obtain ⟨H,p⟩ := v r hr
  obtain ⟨P,hP⟩ := p i
  obtain ⟨Q,hQ⟩ := p j
  simpa [r,hij.symm] using match_close he hP hQ

theorem allNear_iff [Fintype I] [Nontrivial I] (A : ∀ i, Model (Y i) S m) :
    AllNear A ↔ OneGram (fun i => copies (A i)) := by
  constructor
  · intro h
    apply (pair_iff (fun i => copies_nonempty (A i))).mp
    exact fun i j hij => nearPair_limit _ _ (allNear_pair A h i j hij)
  intro h ε he
  obtain ⟨H,b⟩ := (stable_kernel A).mpr h
  choose δ pos small using fun i => b i ε he
  obtain ⟨j,_,low⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
  refine ⟨δ j,pos j,fun f hf => ⟨H,fun i => ?_⟩⟩
  obtain ⟨x,⟨hx,l⟩,eq⟩ := hf i
  rw [← eq]
  exact small i x hx (lt_of_lt_of_le l (low i (Finset.mem_univ _)))

theorem uniform_anchor [Fintype I] [Nontrivial I] (A : ∀ i, Model (Y i) S m) :
    AllNear A ↔ commonLimit A := (allNear_iff A).trans (stable_kernel A).symm

end
end Stable
