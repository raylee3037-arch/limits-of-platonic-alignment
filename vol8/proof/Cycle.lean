import Direction
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A closed chain of n visible directions, with vertex n identified
with vertex 0. Test all O(2) sign assignments by one angle sum. -/
namespace Relations
noncomputable section
open Finset Real
def excursion (s : ℕ → Bool) (a : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range n, ((if s (i+1) then a i else 0) - (if s i then a i else 0))

def chain (n : ℕ) (a : ℕ → ℝ) (s : ℕ → Bool) (u : ℕ → Circle) :=
  ∀ i<n, planeMap (s i) (u i) (Circle.exp (a i))=
    planeMap (s (i+1)) (u (i+1)) (Circle.exp (a i))

theorem direction_change (s t : Bool) (a : ℝ) :
    stepRatio s t (Circle.exp a) =
     Circle.exp (2*((if t then a else 0)-(if s then a else 0))) := by
  have h (b : Bool) : orientCircle b (Circle.exp a)=Circle.exp (a-2*(if b then a else 0)) := by
    cases b
    · simp [orientCircle]
    · rw [orientCircle,ite_eq_left rfl,ite_eq_left rfl,show a-2*a= -a by ring,Circle.exp_neg]
  rw [stepRatio,h,h,← Circle.exp_sub]
  congr 1
  ring

variable {s : ℕ → Bool} {a : ℕ → ℝ} {n : ℕ} {u : ℕ → Circle}

theorem chain_value (e : chain n a s u) {k : ℕ} (ok : k≤n) :
    u k=u 0*Circle.exp (2*excursion s a k) := by
  induction k with
  | zero => simp [excursion]
  | succ k ih =>
    have h := one_line.mp (e k ok)
    rw [h,ih (by omega),direction_change,excursion,excursion,sum_range_succ,
      mul_add,Circle.exp_add,mul_assoc]

theorem chain_example (n : ℕ) (a : ℕ → ℝ) (s : ℕ → Bool) :
    chain n a s (fun k => Circle.exp (2*excursion s a k)) := by
  intro i _
  rw [one_line,direction_change]
  simp only [excursion,sum_range_succ,mul_add,Circle.exp_add]

theorem sign_closure_iff (n : ℕ) (a : ℕ → ℝ) (s : ℕ → Bool) :
    (∃ u, chain n a s u ∧ u n=u 0) ↔ ∃ k : ℤ, excursion s a n=k*π := by
  have h : Circle.exp (2*excursion s a n)=1 ↔ ∃ k : ℤ, excursion s a n=k*π := by
    rw [Circle.exp_eq_one]
    exact exists_congr fun k => by constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨u,c,e⟩
    apply h.mp
    exact mul_left_cancel ((chain_value c le_rfl).symm.trans (e.trans (mul_one _).symm))
  · intro z
    exact ⟨_,chain_example n a s,by rw [h.mpr z]; simp [excursion]⟩

def circleMatch (n : ℕ) (a : ℕ → ℝ) (F : ℕ → OPlane) :=
  F n=F 0 ∧ ∀ i<n, F i (Circle.exp (a i))=F (i+1) (Circle.exp (a i))
def circleRigid (n : ℕ) (a : ℕ → ℝ) :=
  ∀ F, circleMatch n a F → ∀ i≤n, F i=F 0

theorem circle_rigid_iff (n : ℕ) (a : ℕ → ℝ) :
    circleRigid n a ↔
      ∀ s, s n=s 0 → (∃ k : ℤ, excursion s a n=k*π) → ∀ i≤n, s i=s 0 := by
  constructor
  · intro h s hs e i hi
    obtain ⟨u,a',b⟩ := (sign_closure_iff n a s).mpr e
    let F j := planeMap (s j) (u j)
    have g : circleMatch n a F := ⟨by simp only [F,hs,b],a'⟩
    exact fixed_orientation (h F g i hi)
  · intro test F g
    choose s u h using fun i => orientation_available (F i)
    have c : chain n a s u := by
      intro i hi
      simpa only [h] using g.2 i hi
    have q : planeMap (s n) (u n)=planeMap (s 0) (u 0) := by
      rw [← h,← h,g.1]
    have e := fixed_orientation q
    have z : u n=u 0 := by
      have b := one_line.mp (LinearIsometryEquiv.congr_fun q ((1:Circle):ℂ))
      rwa [e,one_orientation,mul_one,eq_comm] at b
    have t := test s e ((sign_closure_iff n a s).mp ⟨u,c,z⟩)
    intro i hi
    have eq : excursion s a i=0 := by
      apply sum_eq_zero
      intro j hj
      have b : j < i := mem_range.mp hj
      rw [t j (by omega),t (j+1) (by omega),sub_self]
    rw [h,h,t i hi,chain_value c hi,eq,mul_zero,Circle.exp_zero,mul_one]

end
end Relations
