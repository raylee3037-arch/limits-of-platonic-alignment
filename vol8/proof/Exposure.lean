import CrossTask

/-! A sharp two-cue trace budget with a strict equality characterization.
One weight per principal direction may be spent across both signs. -/
namespace Relations
noncomputable section
open Finset Approx Align Matrix
open scoped InnerProductSpace Matrix

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ}

def boundCell (w d r x y : ℝ) := (w-r)*(x^2+y^2) - d*(x-y)^2
def boundRow (u : Frame E m) (v : Frame F m) (w d : Fin m → ℝ) (r : ℝ) (x : E) (y : F) :=
  2*r + ∑ i, boundCell (w i) (d i) r ⟪u i,x⟫_ℝ ⟪v i,y⟫_ℝ
def sameBasis (u f : Frame E m) (v g : Frame F m) :=
  ∃ R : Ax m, Orth R ∧ f=act R u ∧ g=act R v

theorem all_zero {I : Type} [Fintype I] {z : I → ℝ}
    (pos : ∀ i, 0≤ z i) (h : ∑ i, z i ≤ 0) (i : I) : z i=0 :=
  le_antisymm ((single_le_sum (fun j _ => pos j) (mem_univ i)).trans h) (pos i)

theorem all_tight {I : Type} [Fintype I] {b c : I → ℝ}
    (h : ∀ i, b i ≤ c i) (e : ∑ i, c i ≤ ∑ i, b i) (i : I) : b i=c i := by
  have g := all_zero (z:=fun i => c i - b i) (fun j => sub_nonneg.mpr (h j))
    (by rw [sum_sub_distrib];exact sub_nonpos.mpr e) i
  exact (sub_eq_zero.mp g).symm

theorem cells_sharp {X Y : Fin m → ℝ} {w d r : ℝ}
    (hx : ∑ j, X j^2 ≤ 1) (hy : ∑ j, Y j^2 ≤ 1) (hw : r<w) (hd : 0<d) :
    (∑ j, boundCell w d r (X j) (Y j)) ≤ 2*(w-r) ∧
    ((∑ j, boundCell w d r (X j) (Y j))=2*(w-r) →
      (∑ j, X j^2)=1 ∧ ∀ j, X j=Y j) := by
  have a : 0 ≤ ∑ j, (X j - Y j)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have b:=mul_nonneg hd.le a
  have p := mul_nonneg (sub_nonneg.mpr hw.le) (sub_nonneg.mpr hx)
  have q := mul_nonneg (sub_nonneg.mpr hw.le) (sub_nonneg.mpr hy)
  simp only [boundCell,sum_sub_distrib,← mul_sum,sum_add_distrib]
  refine ⟨by linarith only [p,q,b],fun he => ?_⟩
  constructor
  · by_contra ne
    have := mul_pos (sub_pos.mpr hw) (sub_pos.mpr (lt_of_le_of_ne hx ne))
    linarith only [he,this,q,b]
  · intro j
    have h : ∑ j, (X j - Y j)^2 ≤ 0 := by
      by_contra! h
      linarith only [he,p,q,mul_pos hd h]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (all_zero (z:=fun j => (X j-Y j)^2)
      (fun _ => sq_nonneg _) h j))

variable {u f : Frame E m} {v g : Frame F m} {w d : Fin m → ℝ} {r : ℝ}
theorem full_cols (hu : Orthonormal ℝ u) (hf : Orthonormal ℝ f)
    (e : ∀ i, (∑ j, ⟪u i,f j⟫_ℝ^2)=1) :
    f=act (coord u f) u ∧ Orth (coord u f) := by
  apply full_rows hu hf
  apply all_tight (c:=fun _ => 1) (coord_cap hu hf)
  simp only [rowPower,coord,Matrix.of_apply]
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun i _ => (e i).symm)

theorem trace_ceiling (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (hf : Orthonormal ℝ f) (hg : Orthonormal ℝ g)
    (hw : ∀ i, r < w i) (hd : ∀ i, 0 < d i) :
    (∑ j, boundRow u v w d r (f j) (g j)) ≤ ∑ i, 2*w i ∧
    ((∑ i, 2*w i) ≤ ∑ j, boundRow u v w d r (f j) (g j) → sameBasis u f v g) := by
  let z (i : Fin m) := ∑ j, boundCell (w i) (d i) r ⟪u i,f j⟫_ℝ ⟪v i,g j⟫_ℝ
  have h (i : Fin m) := cells_sharp (local_cap hu hf i) (local_cap hv hg i) (hw i) (hd i)
  have p (i : Fin m) : 2*r+z i ≤ 2*w i := by
    have e : z i ≤ 2*(w i-r) := (h i).1
    linarith
  have split : (∑ j, boundRow u v w d r (f j) (g j)) = ∑ i, (2*r+z i) := by
    simp only [boundRow,z,sum_add_distrib]
    congr 1
    rw [sum_comm]
  rw [split]
  refine ⟨sum_le_sum (fun i _ => p i),fun eq => ?_⟩
  have a (i : Fin m) : z i=2*(w i-r) := by linarith only [all_tight p eq i]
  have h1 (i) := (h i).2 (a i)
  obtain ⟨e,orth⟩ := full_cols hu hf (fun i => (h1 i).1)
  have h2 (i : Fin m) : (∑ j, ⟪v i,g j⟫_ℝ^2)=1 := by
    simp only [← (h1 i).2]
    exact (h1 i).1
  have ce : coord v g=coord u f := Matrix.ext fun j i => ((h1 i).2 j).symm
  exact ⟨_,orth,e,by rw [← ce]; exact (full_cols hv hg h2).1⟩

end
end Relations
