import Agreement

/-! Replace just one column. Every competitor built here uses a unit
direction at each cue, so global whitening alone is never substituted
for the two required per-cue constraints. -/
namespace Relations
noncomputable section
open Finset
open scoped InnerProductSpace Matrix
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ}

def patch (u : Frame E m) (i : Fin m) (x : E) (j : Fin m) := if j=i then x else u j
def NewAt (u : Frame E m) (i : Fin m) (x : E) :=
  ‖x‖=1 ∧ ∀ j, j≠i → ⟪u j,x⟫_ℝ=0

variable {p : Game E F m} {u : Frame E m} {i : Fin m} {x : E} {y : F}

theorem patch_white (h : Orthonormal ℝ u) (hx : NewAt u i x) :
    Orthonormal ℝ (patch u i x) := by
  rw [orthonormal_iff_ite]
  intro j k
  by_cases a : j=i
  · subst j
    by_cases b : k=i
    · subst k; simp [patch,hx.1]
    · simp [patch,b,Ne.symm b,real_inner_comm (u k) x,hx.2 k b]
  · by_cases b : k=i
    · subst k; simp [patch,a,hx.2 j a]
    · simp [patch,a,b,orthonormal_iff_ite.mp h]

theorem unchanged (h : Orthonormal ℝ u) (i : Fin m) : NewAt u i (u i) :=
  ⟨h.norm_eq_one i,fun _ e => h.2 e⟩

theorem one_rival (t : NoRival p) (hx : NewAt p.u i x) (hy : NewAt p.v i y)
    (r : 2*strength p i ≤ rawRow p.u p.v p.K p.L p.a p.b x y) :
    anchored p (patch p.u i x) (patch p.v i y) := by
  refine t _ _ ⟨patch_white p.hu hx,patch_white p.hv hy⟩ ?_
  intro j
  by_cases h : j=i
  · subst j;simpa [patch] using r
  · simp [patch,h,reference_row]

theorem left_unique (t : NoRival p) (hx : NewAt p.u i x)
    (r : 2*strength p i ≤ rawRow p.u p.v p.K p.L p.a p.b x (p.v i)) :
    x=p.u i := by
  obtain ⟨R,_,l,q⟩ := one_rival t hx (unchanged p.hv i) r
  have eq : patch p.v i (p.v i)=p.v := by funext j;by_cases z : j=i <;> simp [patch,z]
  rw [eq] at q
  have hR : R=1 := act_unique p.hv (q.symm.trans (act_one p.v).symm)
  rw [hR,act_one] at l
  simpa [patch] using congrFun l i

theorem raw_expand (p : Game E F m) (x : E) (y : F) :
    rawRow p.u p.v p.K p.L p.a p.b x y =
      p.a*(unitSum p.u x+unitSum p.v y)+2*p.b*⟪x,p.K y⟫_ℝ := by
  simp only [rawRow,nextCue,inner_add_left,real_inner_smul_left,proj_power,
    real_inner_comm x (p.K y),← p.dual x y]
  ring

theorem direction_power (h : Orthonormal ℝ u) (i : Fin m) :
    unitSum u (u i)=1 := by rw [← proj_power,proj_frame h,real_inner_self_eq_norm_sq,
      h.norm_eq_one,one_pow]

theorem positive_necessary (t : NoRival p) (i : Fin m) : 0 < p.s i := by
  by_contra! e
  have z:=le_antisymm e (p.hs i)
  have h : NewAt p.u i (-p.u i) :=
    ⟨by rw [norm_neg,p.hu.norm_eq_one], fun j ne => by rw [inner_neg_right,p.hu.2 ne,neg_zero]⟩
  have a : unitSum p.u (-p.u i)=1 := by
    simp only [unitSum,inner_neg_right,neg_sq]
    exact direction_power p.hu i
  have bad : -p.u i=p.u i := by
    apply left_unique t h
    rw [raw_expand,a,direction_power p.hv,inner_neg_left,p.angle,ite_eq_left rfl,strength,z]
    exact le_of_eq (by ring)
  have q := congrArg (fun w => ⟪w,p.u i⟫_ℝ) bad
  simp only [inner_neg_left,real_inner_self_eq_norm_sq,p.hu.norm_eq_one,one_pow] at q
  linarith

theorem off_rival (t : NoRival p) (i : Fin m) (hx : ‖x‖=1) (hy : ‖y‖=1)
    (ax : Away p.u x) (ay : Away p.v y) : p.b*⟪x,p.K y⟫_ℝ < strength p i := by
  by_contra! h
  have sc : 2*strength p i ≤ rawRow p.u p.v p.K p.L p.a p.b x y := by
    rw [raw_expand,← proj_power,← proj_power,proj_away ax,proj_away ay,
      inner_zero_left,inner_zero_left]
    linarith
  obtain ⟨R,o,l,_⟩ := one_rival t ⟨hx,fun j _ => ax j⟩ ⟨hy,fun j _ => ay j⟩ sc
  have e : R=coord p.u (patch p.u i x) := by rw [l,coord_act p.hu]
  have z := row_orth o i
  rw [e] at z
  unfold Away at ax
  simp [rowPower,coord,patch,ax] at z

end
end Relations
