import Returns

/-! The quantity scored below differs from negative squared prediction
loss only by the constant target energy, in units without the factor 1/2
for the two equiprobable cues. Predictors are chosen at the same time as
the two frames. Arbitrary heads need not attain their supremum. -/
namespace Relations
noncomputable section
open Finset
open scoped InnerProductSpace Matrix
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ}

structure Game (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (m : ℕ) where
  u : Frame E m
  v : Frame F m
  K : F →ₗ[ℝ] E
  L : E →ₗ[ℝ] F
  a : ℝ
  b : ℝ
  s : Fin m → ℝ
  hu : Orthonormal ℝ u
  hv : Orthonormal ℝ v
  dual : Dual K L
  angle : ∀ i j, ⟪u i,K (v j)⟫_ℝ=if i=j then s i else 0
  ha : 0<a
  hb : 0<b
  hs : ∀ i, 0≤s i

variable (p : Game E F m)
def strength (i : Fin m) := p.a+p.b*p.s i

def anchored (f : Frame E m) (g : Frame F m) := sameBasis p.u f p.v g
def requested (f : Frame E m) (g : Frame F m) :=
  (∃ A, Orth A ∧ f=act A p.u) ∧ (∃ B, Orth B ∧ g=act B p.v)
def whitened (f : Frame E m) (g : Frame F m) := Orthonormal ℝ f ∧ Orthonormal ℝ g

def raw (f : Frame E m) (g : Frame F m) :=
  ∑ i, rawRow p.u p.v p.K p.L p.a p.b (f i) (g i)
def RawFit (f : Frame E m) (g : Frame F m) :=
  whitened f g ∧ ∀ x y, whitened x y → raw p x y ≤ raw p f g

abbrev Head (E F : Type) (m : ℕ) :=
  Frame E m → Frame F m → Frame E m → Frame F m → Prop

def diagOut (d : Fin m → ℝ) (f : Frame E m) (j : Fin m) := d j • f j
def DiagonalOK (h : Head E F m) :=
  ∀ f g d, h f g (diagOut d f) (diagOut d g)
def LinearHead : Head E F m := fun f g z w => ∃ A : Ax m, z=act A f ∧ w=act A g

theorem diagonal_linear : DiagonalOK (LinearHead : Head E F m) := by
  intro f g d
  refine ⟨Matrix.diagonal d,?_,?_⟩ <;> funext j <;>
    simp [diagOut,act,Matrix.diagonal_apply,ite_smul]

def value (x y : E) := 2*⟪x,y⟫_ℝ-‖y‖^2
def pay (f : Frame E m) (g : Frame F m) (z : Frame E m) (w : Frame F m) :=
  ∑ i, (value (nextCue p.u p.K p.a p.b (f i) (g i)) (z i)+
         value (nextCue p.v p.L p.a p.b (g i) (f i)) (w i))

def Fit (h : Head E F m) (f : Frame E m) (g : Frame F m) :=
  whitened f g ∧ ∃ z w, h f g z w ∧
    ∀ x y a b, whitened x y → h x y a b → pay p x y a b ≤ pay p f g z w

theorem strength_pos (i : Fin m) : 0 < strength p i :=
  add_pos_of_pos_of_nonneg p.ha (mul_nonneg p.hb.le (p.hs i))

theorem reverse_angle (i j : Fin m) :
    ⟪p.v i,p.L (p.u j)⟫_ℝ=if i=j then p.s i else 0 := by
  rw [real_inner_comm,← p.dual,p.angle]
  by_cases e : i=j
  · subst j; rfl
  · simp [e,Ne.symm e]

theorem reference_row (i : Fin m) :
    rawRow p.u p.v p.K p.L p.a p.b (p.u i) (p.v i)=2*strength p i := by
  simp only [rawRow,nextCue,proj_frame p.hu,proj_frame p.hv,inner_add_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq,p.hu.norm_eq_one,p.hv.norm_eq_one,
    real_inner_comm (p.u i) (p.K _),real_inner_comm (p.v i) (p.L _),
    p.angle,reverse_angle p,↓reduceIte,strength]
  ring

theorem reference_raw : raw p p.u p.v=∑ i, 2*strength p i :=
  sum_congr rfl fun i _ => reference_row p i

theorem pay_row_diag {x : E} {y : F} (hx : ‖x‖=1) (hy : ‖y‖=1) (d : ℝ) :
    value (nextCue p.u p.K p.a p.b x y) (d • x)+
    value (nextCue p.v p.L p.a p.b y x) (d • y) =
    2*d*rawRow p.u p.v p.K p.L p.a p.b x y - 2*d^2 := by
  simp only [value,rawRow,real_inner_smul_right,norm_smul,hx,hy,Real.norm_eq_abs,
    mul_one,sq_abs]
  ring

theorem reference_pay :
    pay p p.u p.v (diagOut (strength p) p.u) (diagOut (strength p) p.v) =
      ∑ i, 2*(strength p i)^2 := by
  unfold pay diagOut
  apply sum_congr rfl
  intro i _
  rw [pay_row_diag p (p.hu.norm_eq_one i) (p.hv.norm_eq_one i),reference_row]
  ring

theorem value_upper (x y : E) : value x y ≤ ‖x‖^2 := by
  have hn := sq_nonneg ‖x-y‖
  rw [norm_sub_sq_real] at hn
  unfold value
  linarith

theorem pay_upper (f : Frame E m) (g : Frame F m) (z : Frame E m) (w : Frame F m) :
    pay p f g z w ≤ ∑ j, powerRow p.u p.v p.K p.L p.a p.b (f j) (g j) :=
  sum_le_sum fun _ _ => add_le_add (value_upper _ _) (value_upper _ _)

end
end Relations
