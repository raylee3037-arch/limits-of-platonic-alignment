import Margins
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The equilateral normalization is S = 2^(H/(3/2)).
The interface below is for an individual compatible point. Its direct-sum rule
is never imposed on the supremum. Only real local maps are needed. -/
namespace Blind
noncomputable section
open Finset

variable {I J : Type} [Fintype I] [Fintype J]

def From (V : Tri J) (T : Tri I) := ∃ A B C : J → I → ℝ,
  ∀ i j k, ev T (A i) (B j) (C k) = V i j k

theorem capacity {T : Tri I} [DecidableEq J] (h : Gets T J) :
    Fintype.card J ≤ Fintype.card I := by
  obtain ⟨A,B,C,h⟩ := h
  let X : Matrix J I ℝ := Matrix.of A
  let Y : Matrix I J ℝ := Matrix.of fun a j => ∑ b, ∑ c, B j b * C j c * T a b c
  have he : X * Y = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    by_cases e : i = j <;> simpa [X,Y,ev,unit3,delta,mul_sum,mul_assoc,e] using h i j j
  have hr := (Matrix.rank_mul_le_left X Y).trans (Matrix.rank_le_card_width X)
  rwa [he, Matrix.rank_one] at hr

def blocks (F : Fin 3 → Tri I) : Tri (Fin 3 × I) :=
  fun i j k => if i.1 = j.1 ∧ i.1 = k.1 then F i.1 i.2 j.2 k.2 else 0

variable [DecidableEq I]

theorem collapse (F : Fin 3 → Tri I) :
    From (fun i j k => ∑ r, F r i j k) (blocks F) := by
  let P : I → Fin 3 × I → ℝ := fun i r => delta i r.2
  refine ⟨P,P,P,?_⟩
  intro i j k
  simp [P,ev,blocks,Fintype.sum_prod_type,delta,ite_mul,mul_ite,ite_and]

def limbs (z : I) : Fin 3 → Tri I :=
  ![fun i j k => delta i z * wire z j k, fun i j k => delta j z * wire z i k,
    fun i j k => delta k z * wire z i j]

theorem cw_from_blocks (z : I) : From (cw z) (blocks (limbs z)) := by
  have e : cw z = fun i j k => ∑ r, limbs z r i j k := by
    funext i j k
    simp [cw,limbs,Fin.sum_univ_succ,add_assoc]
  rw [e]
  exact collapse _

theorem scaled_from (z : I) : From (heavy z) (unit3 (I := I)) := by
  refine ⟨fun i a => wt z i * delta i a, delta, delta, ?_⟩
  intro i j k
  unfold heavy
  rw [← pick unit3 i j k]
  simp only [ev,mul_sum,mul_assoc]

theorem both_from (B C : Sq I) (T : Tri I) : From (both B C T) T := by
  refine ⟨delta,B,C,?_⟩
  intro i j k
  simp [ev,both,swap,mix,dot,delta,ite_mul,mul_sum,mul_assoc]

structure Point (z : I) where
  val : Tri I → ℝ
  wide : Tri (Fin 3 × I) → ℝ
  nonneg : ∀ T, 0 ≤ val T
  localMap : ∀ {V T}, From V T → val V ≤ val T
  project : ∀ {V T}, From V T → val V ≤ wide T
  direct : ∀ F, wide (blocks F) = ∑ r, val (F r)
  triple : val unit3 = Fintype.card I
  edge : ∀ r, val (limbs z r) ^ 3 = ((Fintype.card I : ℝ) - 1)^2

variable {z : I}

theorem valued (p : Point z) {T : Tri I} (l : Gets T I) (u : From T (unit3 (I := I))) :
    p.val T = Fintype.card I := by
  rw [← p.triple]
  exact le_antisymm (p.localMap u) (p.localMap l)

theorem paid (p : Point z) (hd : 1 < Fintype.card I) :
    p.val (heavy z) = Fintype.card I := valued p (heavy_gets z hd) (scaled_from z)

theorem cheap (p : Point z) :
    p.val (cw z)^3 ≤ 27*((Fintype.card I : ℝ) - 1)^2 := by
  have h := p.project (cw_from_blocks z)
  rw [p.direct] at h
  let a := p.val (limbs z 0)
  have he (r) : p.val (limbs z r) = a := by
    exact (Odd.strictMono_pow (by decide : Odd 3)).injective ((p.edge r).trans (p.edge 0).symm)
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  calc
    _ ≤ (3*a)^3 := pow_le_pow_left₀ (p.nonneg _) h 3
    _ = _ := by rw [mul_pow, show a^3 = _ from p.edge 0]; norm_num

theorem strict_threshold (x : ℝ) (hx : 25 ≤ x) : 27 * (x - 1)^2 < x^3 := by
  have h : 0 ≤ (x-25)^3 := by exact pow_nonneg (by linarith) 3
  linarith only [h,sq_nonneg (x-25),hx]

theorem planar_gap (p : Point z) (hd : 25 ≤ Fintype.card I) :
    p.val (cw z) < p.val (heavy z) := by
  rw [paid p (by omega)]
  exact (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.mp
    ((cheap p).trans_lt (strict_threshold _ (by exact_mod_cast hd)))

theorem rotated_bounds {B C : Sq I} (f : Pair z B C) (p : Point z)
    (hd : 1 < Fintype.card I) :
    p.val (both B C (heavy z)) = Fintype.card I ∧
    p.val (both B C (cw z)) ^ 3 ≤ 27 * ((Fintype.card I : ℝ) - 1)^2 := by
  constructor
  · have lo : From unit3 (both B C (heavy z)) :=
      (both_gets f.left.cols f.right.cols _ I).mpr (heavy_gets z hd)
    exact le_antisymm ((p.localMap (both_from _ _ _)).trans_eq (paid p hd))
      (p.triple ▸ p.localMap lo)
  · exact (pow_le_pow_left₀ (p.nonneg _) (p.localMap (both_from _ _ _)) 3).trans (cheap p)

/-- Least upper bounds may range over different maximizing points for the two inputs. -/
theorem envelope_gap {B C : Sq I} (f : Pair z B C) (hd : 25 ≤ Fintype.card I)
    (S : Set (Point z)) (hne : S.Nonempty) (a b : ℝ)
    (ha : IsLUB ((fun p => p.val (both B C (heavy z))) '' S) a)
    (hb : IsLUB ((fun p => p.val (both B C (cw z))) '' S) b) :
    a = Fintype.card I ∧ b^3 ≤ 27 * ((Fintype.card I : ℝ)-1)^2 ∧ b < a := by
  obtain ⟨p,hp⟩ := hne
  have e (q : Point z) := rotated_bounds f q (by omega)
  have he : a = Fintype.card I := by
    refine le_antisymm (ha.2 ?_) ((e p).1 ▸ ha.1 ⟨p,hp,rfl⟩)
    rintro _ ⟨q,_,rfl⟩
    exact (e q).1.le
  let r := 3 * p.val (limbs z 0)
  have hr : r^3 = 27 * ((Fintype.card I : ℝ)-1)^2 := by
    unfold r; rw [mul_pow,p.edge]; norm_num
  have hu : b ≤ r := by
    apply hb.2
    rintro _ ⟨q,_,rfl⟩
    exact (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp ((e q).2.trans_eq hr.symm)
  have h3 := (Odd.strictMono_pow (by decide : Odd 3)).monotone hu
  rw [hr] at h3
  refine ⟨he,h3,?_⟩
  rw [he]
  exact (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.mp
    (h3.trans_lt (strict_threshold _ (by exact_mod_cast hd)))

end
end Blind
