import Triple
import Separation

/-! Re-use the very same examples of project 002. The new readout gives
the first index to both modalities. Positive support, not tensor subrank,
determines the number of exactly shared whitened coordinates. -/

namespace Align
noncomputable section
open Blind Finset
variable {I : Type} [Fintype I] [DecidableEq I] {z : I} {B C : Sq I}

theorem sign_cases {t : ℝ} (ht : t^2 = 1) : t = 1 ∨ t = -1 := by
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using ht)

theorem signs_present (b : Signs z B) {i : I} (hi : i ≠ z) {t : ℝ} (ht : t^2 = 1) :
    ∃ j, B j i = t := by
  have : Nonempty I := ⟨z⟩
  by_contra! h
  have e (j : I) : B j i = -t := by
    rcases sign_cases (b.sign j i) with e|e <;> rcases sign_cases ht with e'|e' <;>
      first | exact False.elim (h j (e.trans e'.symm)) | simp [e,e']
  have r := rowsum b i
  have hd : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h0 : t ≠ 0 := by intro hh; simp [hh] at ht
  simp [e,delta,Ne.symm hi,hd,h0] at r

theorem heavy_support (p : Pair z B C) (hd : 4 ≤ Fintype.card I) (i j k : I) :
    both B C (heavy z) i j k ≠ 0 := by
  have h : (4:ℝ) ≤ Fintype.card I := by exact_mod_cast hd
  have e : (both B C (heavy z) i j k)^2 > 0 := by
    rw [heavy_entry,mul_pow,mul_pow,p.left.sign,p.right.sign,weight_sq]
    split <;> linarith
  exact fun he => by simp [he] at e

theorem cw_support (p : Pair z B C) (hd : 4 ≤ Fintype.card I) (i j k : I) :
    both B C (cw z) i j k ≠ 0 ↔ B j i = C k i := by
  rw [cw_entry p]
  by_cases hi : i = z
  · subst i
    simp only [ite_true,p.left.first,p.right.first,iff_true]
    have e := p.cross j k
    have h : (4:ℝ) ≤ Fintype.card I := by exact_mod_cast hd
    intro he
    rw [sub_eq_zero.mp he] at e
    linarith
  · simp only [hi, ite_false]
    rcases sign_cases (p.left.sign j i) with b|b <;>
      rcases sign_cases (p.right.sign k i) with c|c <;> norm_num [b,c]

abbrev Code (z : I) := I ⊕ {i : I // i ≠ z}

def code (z i : I) (t : ℝ) : Code z :=
  if h : i = z then .inl i else if t = 1 then .inl i else .inr ⟨i,h⟩

def decode (z : I) : Code z → I × ℝ
  | .inl i => (i,1)
  | .inr i => (i.val,-1)

theorem code_size (z : I) : Fintype.card (Code z) = Fintype.card I + (Fintype.card I - 1) := by
  classical
  rw [Fintype.card_sum,Fintype.card_subtype_compl (fun i => i = z),Fintype.card_subtype_eq]

theorem decode_code (b : Signs z B) (i j : I) : decode z (code z i (B j i)) = (i,B j i) := by
  by_cases h : i = z
  · simp [h,b.first,code,decode]
  rcases sign_cases (b.sign j i) with e|e <;> norm_num [code,decode,h,e]
def cwLabel (z : I) (B C : Sq I) (s : Event (both B C (cw z))) : Code z :=
  code z s.val.1 (B s.val.2.1 s.val.1)

theorem cw_blocks (p : Pair z B C) (hd : 4 ≤ Fintype.card I) :
    Blocks (leftView (both B C (cw z))) (rightView (both B C (cw z))) (cwLabel z B C) := by
  have supp := cw_support p hd
  have side (s : Event (both B C (cw z))) :
      B s.val.2.1 s.val.1 = C s.val.2.2 s.val.1 := (supp _ _ _).mp s.property
  constructor
  · rintro (i | ⟨i,hi⟩)
    · by_cases hi : i = z
      · subst i
        exact ⟨⟨(z,z,z),(supp _ _ _).mpr (by simp [p.left.first,p.right.first])⟩,
          by simp [cwLabel,code]⟩
      obtain ⟨j,hj⟩ := signs_present p.left hi (show (1:ℝ)^2 = 1 by norm_num)
      obtain ⟨k,hk⟩ := signs_present p.right hi (show (1:ℝ)^2 = 1 by norm_num)
      exact ⟨⟨(i,j,k),(supp _ _ _).mpr (hj.trans hk.symm)⟩,by simp [cwLabel,code,hj,hi]⟩
    · obtain ⟨j,hj⟩ := signs_present p.left hi (show (-1:ℝ)^2 = 1 by norm_num)
      obtain ⟨k,hk⟩ := signs_present p.right hi (show (-1:ℝ)^2 = 1 by norm_num)
      exact ⟨⟨(i,j,k),(supp _ _ _).mpr (hj.trans hk.symm)⟩,by norm_num [cwLabel,code,hj,hi]⟩
  · intro s t h
    exact congrArg (fun a : I × I => code z a.1 (B a.2 a.1)) h
  · intro s t h
    unfold cwLabel
    rw [side s,side t]
    exact congrArg (fun a : I × I => code z a.1 (C a.2 a.1)) h
  · intro s t h
    have e := congrArg (decode z) h
    simp only [cwLabel,decode_code p.left, Prod.mk.injEq] at e
    have hst : B s.val.2.1 s.val.1 = C t.val.2.2 s.val.1 :=
      e.2.trans ((side t).trans (congrArg (C t.val.2.2) e.1.symm))
    exact ⟨⟨(s.val.1,s.val.2.1,t.val.2.2),(supp _ _ _).mpr hst⟩,rfl,Prod.ext e.1 rfl⟩

theorem original (p : Pair z B C) (hd : 4 ≤ Fintype.card I) :
    let d := Fintype.card I
    let T := both B C (heavy z)
    let V := both B C (cw z)
    grams T = grams V ∧ observations T = observations V ∧
    Exact T d ∧ Exact V 3 ∧
    (∀ m, Context T m ↔ m + 1 ≤ d) ∧ (∀ m, Context V m ↔ m + 2 ≤ 2*d) := by
  obtain ⟨hg,ho,_,_,ht,hv⟩ := three_site p hd
  have : Nonempty I := ⟨z⟩
  have hc := cw_blocks p hd
  obtain ⟨s,_⟩ := hc.onto (.inl z)
  have : Nonempty (Event (both B C (cw z))) := ⟨s⟩
  refine ⟨hg,ho,ht,hv,full_context (heavy_support p hd),fun m => ?_⟩
  rw [Context,block_count (law_pos _) hc,code_size]
  omega

theorem original64 :
    ∃ (I : Type) (_ : Fintype I) (T V : Tri I), Fintype.card I = 64 ∧
      grams T = grams V ∧ observations T = observations V ∧
      Exact T 64 ∧ Exact V 3 ∧
      (∀ m, Context T m ↔ m ≤ 63) ∧ (∀ m, Context V m ↔ m ≤ 126) := by
  obtain ⟨I,f,d,z,B,C,h,p⟩ := frames 2
  have hd : Fintype.card I = 64 := h
  obtain ⟨hg,ho,ht,hv,a,b⟩ := original p (by omega)
  rw [hd] at ht a b
  exact ⟨I,f,_,_,hd,hg,ho,ht,hv,fun m => (a m).trans (by omega),
    fun m => (b m).trans (by omega)⟩

end
end Align
