import Probes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Delayed control tags. Entropies are in nats. Given the one-variable
binary bound, the planar inequality and its aggregation over arbitrary
finite report alphabets have no discretization of the posteriors. -/
namespace Suspension
open Real Finset Set
noncomputable section

def branchBill (d c : ℝ) : ℝ := min (binEntropy d) (binEntropy c)
def delayTest (u v k d c : ℝ) : ℝ :=
  2*k*(u*d+v*c)-k^2-(u*d-v*c)^2

theorem mark_lower {d c p : ℝ} (dn : 0≤d) (cn : 0≤c)
    (left : d≤p) (right : p≤1-c) :
    branchBill d c ≤ binEntropy p := by
  rcases (left.trans right).eq_or_lt with e | h
  · have q : d=p := by linarith
    rw [←q];exact min_le_left _ _
  let t := (p-d)/(1-c-d)
  have y : 0<1-c-d := by linarith
  have tn : 0≤t := div_nonneg (by linarith) y.le
  have tb : t≤1 := (div_le_one y).mpr (by linarith)
  have w : t*(1-c-d)=p-d := div_mul_cancel₀ _ y.ne'
  have a := strictConcave_binEntropy.concaveOn.2
    (show d∈Icc (0:ℝ) 1 from ⟨dn,by linarith⟩)
    (show 1-c∈Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩)
    (show 0≤1-t by linarith) tn (by ring)
  simp only [smul_eq_mul,binEntropy_one_sub] at a
  rw [show (1-t)*d+t*(1-c)=p by linarith] at a
  unfold branchBill
  linarith [mul_le_mul_of_nonneg_left (min_le_left (binEntropy d) (binEntropy c))
    (show 0≤1-t by linarith),
    mul_le_mul_of_nonneg_left (min_le_right (binEntropy d) (binEntropy c)) tn]

theorem branch_swap (d c : ℝ) : branchBill d c=branchBill c d := min_comm _ _
theorem test_swap (u v k d c : ℝ) : delayTest u v k d c=delayTest v u k c d := by
  unfold delayTest
  ring

theorem bill_edge {d c : ℝ} (p : d+c=1) :
    branchBill d c=binEntropy d := by
  unfold branchBill
  rw [show c=1-d by linarith,binEntropy_one_sub,min_self]

theorem branch_chord {d c a b t : ℝ}
    (dn : 0≤d) (cn : 0≤c) (dc : d+c≤1)
    (an : 0≤a) (bn : 0≤b) (ab : a+b≤1)
    (tn : 0≤t) (tb : t≤1) :
    (1-t)*branchBill d c+t*branchBill a b ≤
    branchBill ((1-t)*d+t*a) ((1-t)*c+t*b) := by
  have aux (e f : ℝ) (en : 0≤e) (eb : e≤1) (fnn : 0≤f) (fb : f≤1)
      (i : branchBill d c≤binEntropy e) (j : branchBill a b≤binEntropy f) :
      (1-t)*branchBill d c+t*branchBill a b ≤ binEntropy ((1-t)*e+t*f) := by
    have l : 0≤1-t := by linarith
    have h := strictConcave_binEntropy.concaveOn.2 (show e∈Icc (0:ℝ) 1 from ⟨en,eb⟩)
      (show f∈Icc (0:ℝ) 1 from ⟨fnn,fb⟩) l tn (by ring)
    simp only [smul_eq_mul] at h
    exact (add_le_add (mul_le_mul_of_nonneg_left i l)
      (mul_le_mul_of_nonneg_left j tn)).trans h
  exact le_min (aux d a dn (by linarith) an (by linarith)
    (min_le_left _ _) (min_le_left _ _)) (aux c b cn (by linarith) bn
      (by linarith) (min_le_right _ _) (min_le_right _ _))

theorem test_chord (u v k d c a b t : ℝ) (same : u*d-v*c=u*a-v*b) :
    delayTest u v k ((1-t)*d+t*a) ((1-t)*c+t*b)=
    (1-t)*delayTest u v k d c+t*delayTest u v k a b := by
  have i : u*((1-t)*d+t*a)-v*((1-t)*c+t*b)=u*d-v*c := by
    linarith only [congrArg (fun r : ℝ => t*r) same]
  unfold delayTest
  rw [i,← same]
  ring

theorem test_positive_side {u v k d c g : ℝ} (up : 0<u) (vp : 0<v)
    (gn : 0≤g) (dn : 0≤d) (cn : 0≤c) (dc : d+c≤1) (pos : v*c≤u*d)
    (edge : ∀ a b : ℝ, 0≤a → 0≤b → a+b=1 →
      g*delayTest u v k a b ≤ branchBill a b) :
    g*delayTest u v k d c ≤ branchBill d c := by
  have axis (z : ℝ) (zn : 0≤z) (zb : z≤1) :
      g*delayTest u v k z 0 ≤ branchBill z 0 := by
    have s : delayTest u v k z 0= -(u*z-k)^2 := by unfold delayTest;ring
    rw [s]
    refine le_trans (mul_nonpos_of_nonneg_of_nonpos gn (neg_nonpos.mpr (sq_nonneg _))) ?_
    exact le_min (binEntropy_nonneg zn zb) (binEntropy_nonneg le_rfl zero_le_one)
  rcases cn.eq_or_lt with h|cp
  · rw [←h]
    exact axis d dn (by linarith)
  let z := (u*d-v*c)/u
  have ze : u*z=u*d-v*c := mul_div_cancel₀ _ up.ne'
  have zn : 0≤z := div_nonneg (sub_nonneg.mpr pos) up.le
  have zb : z≤1 := (div_le_one up).mpr (by nlinarith)
  let b := c+u*(1-d-c)/(u+v)
  have cl : c≤b := le_add_of_nonneg_right
    (div_nonneg (mul_nonneg up.le (by linarith)) (by linarith))
  have bp := cp.trans_le cl
  have be : (u+v)*b=(u+v)*c+u*(1-d-c) := by
    unfold b
    rw [mul_add,mul_div_cancel₀ _ (show u+v≠0 by linarith)]
  have eq : u*z-v*0=u*(1-b)-v*b := by linarith
  have ba : 0≤1-b := by
    apply nonneg_of_mul_nonneg_right _ up
    nlinarith [mul_nonneg up.le zn,mul_nonneg vp.le bp.le]
  let t := c/b
  have tn : 0≤t := div_nonneg cn bp.le
  have tb : t≤1 := (div_le_one bp).mpr cl
  have tc : t*b=c := div_mul_cancel₀ _ bp.ne'
  have td : (1-t)*z+t*(1-b)=d := by
    apply mul_left_cancel₀ up.ne'
    linarith only [ze,congrArg (fun r : ℝ => v*r) tc,
      congrArg (fun r : ℝ => t*r) eq]
  have A := branch_chord zn (show (0:ℝ)≤0 from le_rfl) (by linarith)
    ba bp.le (by linarith) tn tb
  have B := add_le_add (mul_le_mul_of_nonneg_left (axis z zn zb) (show 0≤1-t by linarith))
    (mul_le_mul_of_nonneg_left (edge (1-b) b ba bp.le (by ring)) tn)
  have L := test_chord u v k z 0 (1-b) b t eq
  rw [td,mul_zero,zero_add,tc] at A L
  rw [L]
  linarith only [A,B]

theorem late_cell {u v k g : ℝ}
    (up : 0<u) (vp : 0<v) (gn : 0≤g)
    (edge : ∀ z : ℝ, 0≤z → z≤1 → g*delayTest u v k z (1-z) ≤ binEntropy z)
    (d c : ℝ) (dn : 0≤d) (cn : 0≤c) (dc : d+c≤1) :
    g*delayTest u v k d c ≤ branchBill d c := by
  have e (a b : ℝ) (an : 0≤a) (bn : 0≤b) (p : a+b=1) :
      g*delayTest u v k a b≤branchBill a b := by
    rw [bill_edge p,show b=1-a by linarith]
    exact edge _ an (by linarith)
  rcases le_total (v*c) (u*d) with pos|neg
  · exact test_positive_side up vp gn dn cn dc pos e
  rw [test_swap,branch_swap]
  apply test_positive_side vp up gn cn dn (by linarith) neg
  intro a b an bn h
  rw [test_swap,branch_swap]
  exact e b a bn an (by linarith)

theorem delayed_price {Y : Type} [Fintype Y] (w d c h : Y → ℝ) {u v k g M : ℝ}
    (up : 0<u) (vp : 0<v) (gn : 0≤g)
    (edge : ∀ z : ℝ, 0≤z → z≤1 → g*delayTest u v k z (1-z) ≤ binEntropy z)
    (wn : ∀ y, 0≤w y) (norm : ∑ y,w y=1)
    (dn : ∀ y,0≤d y) (cn : ∀ y,0≤c y) (dc : ∀ y,d y+c y≤1)
    (massD : ∑ y,w y*d y=1/4) (massN : ∑ y,w y*c y=1/2)
    (cap : (∑ y,w y*(u*d y-v*c y)^2)≤M)
    (bill : ∀ y,branchBill (d y) (c y) ≤ h y) :
    g*(2*k*(u/4+v/2)-k^2-M) ≤ ∑ y,w y*h y := by
  have point (y : Y) :
      g*(2*k*(u*(w y*d y)+v*(w y*c y))-k^2*w y-w y*(u*d y-v*c y)^2) ≤
        w y*h y := by
    have e := mul_le_mul_of_nonneg_left
      ((late_cell up vp gn edge _ _ (dn y) (cn y) (dc y)).trans (bill y)) (wn y)
    unfold delayTest at e
    linarith only [e]
  have b := sum_le_sum (s:=univ) fun y _ => point y
  simp only [sum_sub_distrib,←mul_sum,sum_add_distrib,massD,massN,norm] at b
  linarith only [b,mul_le_mul_of_nonneg_left cap gn]

end
end Suspension
