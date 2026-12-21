import Cue
import Mathlib.Tactic.FieldSimp

/-! If the public input reveals the object and the requested answer,
one global function of them can realize a strictly better white fit.
The construction also works at the one shared value on the mouse. -/
namespace Relations
noncomputable section
open Function
def along (f : Reports) (s t a : ℝ) (b : Bool) (i : Item) :=
  (f b i+t*(2*f (!b) i-s*f b i))/a

def local3 (f : Reports) :=
  ((f true 0)^2+(f true 1+f true 2)^2/2+
   (f false 1)^2+(f false 0+f false 2)^2/2)/12

def cross3 (f : Reports) :=
  (f true 0*f false 0+f true 1*f false 1+f true 2*f false 2)/6

def score3 (b : ℝ) (f : Reports) :=
  (1-b)*local3 f+b*cross3 f

variable {s t a b : ℝ}
theorem along_white (hs : s=1 ∨ s= -1) (ha : a^2=1+3*t^2) :
    white3 (along (req3 s) s t a) := by
  have na : a≠0 := by intro e; rw [e] at ha; nlinarith [sq_nonneg t]
  intro j
  rcases hs with rfl|rfl <;> cases j <;>
    norm_num [centered3,unit3,along,req3] <;>
    constructor <;> field_simp <;> linarith

theorem along_value (hs : s=1 ∨ s= -1) (ha : a^2=1+3*t^2) (b : ℝ) :
    score3 b (along (req3 s) s t a) - (1-b+b*s/2)=
     3*t*(b-(1-b+b*s)*t)/(1+3*t^2) := by
  have na : a≠0 := by intro e; rw [e] at ha; nlinarith [sq_nonneg t]
  have nt : 0<1+3*t^2 := by positivity
  rcases hs with rfl|rfl <;>
    norm_num [score3,local3,cross3,along,req3] <;> field_simp <;> rw [ha] <;> ring

def fun3 (f : Reports) (e : Occ) := f e.1 e.2

theorem choose_without_cue (hs : s=1 ∨ s= -1) (t a : ℝ) :
    ∃ u : Item × ℝ → ℝ, ∀ e : Occ,
      u (e.2,fun3 (req3 s) e)=fun3 (along (req3 s) s t a) e := by
  let k (e : Occ) := (e.2,fun3 (req3 s) e)
  have h : FactorsThrough (fun3 (along (req3 s) s t a)) k := by
    rintro ⟨b,i⟩ ⟨c,j⟩ h
    obtain ⟨rfl,q⟩ := Prod.mk.inj h
    cases b <;> cases c
    · rfl
    · rcases hs with rfl|rfl <;> fin_cases i <;> norm_num [fun3,req3] at q
      norm_num [fun3,req3,along]
    · rcases hs with rfl|rfl <;> fin_cases i <;> norm_num [fun3,req3] at q
      norm_num [fun3,req3,along]
    · rfl
  obtain ⟨u,hf⟩ := (factorsThrough_iff _).mp h
  exact ⟨u,fun e => (congrFun hf e).symm⟩

theorem object_blocks {Ω Y : Type} {x : Ω → Occ} {y : Ω → Y}
    (h : FactorsThrough (fun e => (x e).2) y)
    (f : FactorsThrough (fun e => fun3 (req3 s) (x e)) y)
    (hs : s=1 ∨ s= -1) (hb : 0<b) (h1 : b<1) :
    (∃ u : Reports, white3 u ∧ FactorsThrough (fun e => fun3 u (x e)) y ∧
      1-b+b*s/2 < score3 b u) ∧
    (∃ v : Reports, white3 v ∧ FactorsThrough (fun e => fun3 v (x e)) y ∧
      (1-b+b*s/2)^2 < (score3 b v)^2) := by
  let newF (z : ℝ) := along (req3 s) s z (Real.sqrt (1+3*z^2))
  have fit (z : ℝ) : white3 (newF z) ∧
      FactorsThrough (fun e => fun3 (newF z) (x e)) y := by
    obtain ⟨u,hu⟩ := choose_without_cue hs z (Real.sqrt (1+3*z^2))
    refine ⟨along_white hs (Real.sq_sqrt (by positivity)),?_⟩
    intro i j eq
    exact (hu (x i)).symm.trans ((congrArg u (Prod.ext (h eq) (f eq))).trans (hu (x j)))
  have d (z : ℝ) : score3 b (newF z)-(1-b+b*s/2)=
      3*z*(b-(1-b+b*s)*z)/(1+3*z^2) :=
    along_value hs (Real.sq_sqrt (by positivity)) b
  have pos : 1-b+b*s/2 < score3 b (newF (b/2)) := by
    rw [← sub_pos,d]
    have h0 : 0<b-(1-b+b*s)*(b/2) := by rcases hs with rfl|rfl <;> nlinarith
    exact div_pos (mul_pos (by positivity) h0) (by positivity)
  refine ⟨⟨_,(fit _).1,(fit _).2,pos⟩,?_⟩
  rcases le_total 0 (1-b+b*s/2) with e|e
  · exact ⟨newF (b/2),(fit _).1,(fit _).2,by nlinarith⟩
  · have neg : score3 b (newF (-b/2)) < 1-b+b*s/2 := by
      rw [← sub_neg,d]
      have h0 : 0<b-(1-b+b*s)*(-b/2) := by rcases hs with rfl|rfl <;> nlinarith
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) h0) (by positivity)
    exact ⟨newF (-b/2),(fit _).1,(fit _).2,by nlinarith⟩

end
end Relations
