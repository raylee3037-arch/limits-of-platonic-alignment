import SameObject

/-! Two devices have their own training laws and possibly different
observation spaces. Matrices A and B give a device's two principal bases
in the common physical label coordinates. They act on column lists,
so the cross-request polar factor in row notation is Aᵀ B. -/
namespace Relations
noncomputable section
open Matrix
open scoped Matrix
variable {m : ℕ} {A B C D : Ax m}

def OneMap (A B C D : Ax m) :=
  ∃ R, Orth R ∧ C=R*A ∧ D=R*B

theorem common_polar {R : Ax m} (o : Orth R) (A B : Ax m) :
    (R*A)ᵀ*(R*B)=Aᵀ*B := by
  have h : Rᵀ*R=1 := mul_eq_one_comm.mp (show R*Rᵀ=1 from o)
  rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Rᵀ,h,Matrix.one_mul]

theorem one_map_iff (a : Orth A) (c : Orth C) :
    OneMap A B C D ↔ Aᵀ*B=Cᵀ*D := by
  constructor
  · rintro ⟨R,o,rfl,rfl⟩
    exact (common_polar o A B).symm
  · intro e
    have h : Aᵀ*A=1 := mul_eq_one_comm.mp (show A*Aᵀ=1 from a)
    refine ⟨C*Aᵀ,orth_mul c (orth_transpose a),?_,?_⟩
    · rw [Matrix.mul_assoc,h,Matrix.mul_one]
    · rw [Matrix.mul_assoc,e,← Matrix.mul_assoc,show C*Cᵀ=1 from c,Matrix.one_mul]

variable {E F G J : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    {p : Game E F m} {q : Game G J m}
    {f : Frame E m → Frame F m → Prop} {g : Frame G m → Frame J m → Prop}

def PairLoss (p : Game E F m) (f : Frame E m → Frame F m → Prop) :=
    f=RawFit p ∨ ∃ h, DiagonalOK h ∧ WholeHead p h ∧ f=Fit p h

theorem loss_orbit (ok : PairLoss p f) : Universal p f ↔ AllAnchored p f := by
  rcases ok with rfl|⟨_,a,b,rfl⟩
  · exact universal_raw_iff
  · exact universal_head_iff a b

def Across (p : Game E F m) (q : Game G J m)
    (f : Frame E m → Frame F m → Prop) (g : Frame G m → Frame J m → Prop) (A B C D : Ax m) :=
  Universal p f ∧ Universal q g ∧ ∀ u v w z, f u v → g w z →
    OneMap (coord p.u u*A) (coord p.v v*B) (coord q.u w*C) (coord q.v z*D)

theorem order_free (a : Orth A) (c : Orth C)
    (one : PairLoss p f) (two : PairLoss q g) (i : Universal p f) (j : Universal q g)
    {u v w z} (k : f u v) (l : g w z) :
    OneMap (coord p.u u*A) (coord p.v v*B) (coord q.u w*C) (coord q.v z*D) ↔
    Aᵀ*B=Cᵀ*D := by
  obtain ⟨U,o,rfl,rfl⟩ := ((loss_orbit one).mp i).2 _ _ k
  obtain ⟨V,t,rfl,rfl⟩ := ((loss_orbit two).mp j).2 _ _ l
  rw [coord_act p.hu,coord_act p.hv,coord_act q.hu,coord_act q.hv,
    one_map_iff (orth_mul o a) (orth_mul t c),common_polar o,common_polar t]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [FiniteDimensional ℝ G] [FiniteDimensional ℝ J]

theorem local_criterion (ok : PairLoss p f) : Universal p f ↔ ∃ t, Strict p t := by
  rcases ok with rfl|⟨_,a,b,rfl⟩
  · exact same_object_identity p
  · exact same_object_prediction a b

theorem independent_devices (a : Orth A) (c : Orth C)
    (one : PairLoss p f) (two : PairLoss q g) :
    Across p q f g A B C D ↔
    (∃ t, Strict p t) ∧ (∃ t, Strict q t) ∧ Aᵀ*B=Cᵀ*D := by
  rw [← local_criterion one,← local_criterion two]
  constructor
  · rintro ⟨i,j,h⟩
    obtain ⟨u,v,k⟩ := i.1
    obtain ⟨w,z,l⟩ := j.1
    exact ⟨i,j,(order_free a c one two i j k l).mp (h u v w z k l)⟩
  · rintro ⟨i,j,h⟩
    exact ⟨i,j,fun _ _ _ _ k l => (order_free a c one two i j k l).mpr h⟩

end
end Relations
