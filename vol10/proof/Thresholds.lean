import Reach

/-! Necessary state counts for a single object. These apply to any
pair-flat conditional record, without a bound on the number of public cells. -/
namespace Release
noncomputable section
open Finset
variable {v : Word → ℝ} {p q : ℝ}

def states (v : Word → ℝ) := (univ.filter (fun x => 0 < v x)).card

theorem cell_minimum (h : Flat v) : 32 ≤ states v := by
  let A := univ.filter (fun x => 0 < v x)
  have one : ∑ x ∈ A, v x = 1 := by
    rw [← h.one]
    exact sum_subset (filter_subset _ _) (fun x hx z => by
      have bad : ¬ 0 < v x := fun t => z (mem_filter.mpr ⟨hx,t⟩)
      exact le_antisymm (le_of_not_gt bad) (h.nonneg x))
  have bound := sum_le_sum (s:=A) (fun x _ => atom_cap h x)
  rw [one,sum_const,nsmul_eq_mul] at bound
  have c : (32:ℝ) ≤ A.card := by linarith only [bound]
  exact_mod_cast c

set_option maxHeartbeats 3000000 in
theorem allowed_count : ∀ k : Bool,
    (univ.filter fun x : Word => 0 ≤ request k x).card = 52 ∧
    (univ.filter fun x : Word => request k x ≤ 0).card = 52 := by decide

theorem early_minimum {k : Bool} (a : serves v k p) (hp : 0 < p) : 52 ≤ states v := by
  obtain ⟨_,h,w,hw,d,eq⟩ := a
  have ok (x : Word) : 0 ≤ (1-p)*w x := mul_nonneg (sub_nonneg.mpr h) (hw.nonneg x)
  unfold states
  rcases le_total 0 d with h|h
  · rw [← (allowed_count k).1]
    apply card_le_card
    intro x hx
    obtain ⟨hx,t⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx,?_⟩
    rw [eq x]
    linarith only [hp,ok x,mul_nonneg h (show 0 ≤ (request k x:ℝ) by exact_mod_cast t)]
  · rw [← (allowed_count k).2]
    apply card_le_card
    intro x hx
    obtain ⟨hx,t⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx,?_⟩
    rw [eq x]
    linarith only [hp,ok x,
      mul_nonneg_of_nonpos_of_nonpos h (show (request k x:ℝ) ≤ 0 by exact_mod_cast t)]

theorem active_cap (one : serves v false p) (two : serves v true q) :
    let m := 1-(p+q)/2
    |a1 v| ≤ m ∧ |b1 v| ≤ m ∧ |a2 v| ≤ m ∧ |b2 v| ≤ m ∧
    |a3 v| ≤ m ∧ |b3 v| ≤ m := by
  obtain ⟨x1,x2,x3,x4,x5⟩ := waiting_bounds one
  obtain ⟨y1,y2,y3,y4,y5⟩ := waiting_bounds two
  have k := cross_caps (x:=b1 v) (y:=b2 v) (p:=p) (q:=q)
    (by simpa [sub_eq_add_neg] using x4) (by simpa using y4)
  have m := cross_caps (x:=b1 v) (y:=b3 v) (p:=p) (q:=q)
    (by simpa [sub_eq_add_neg] using x5) (by simpa using y5)
  exact ⟨by linarith,k.1,by linarith,k.2,by linarith,m.2⟩

theorem single_phase (x : Digit) {a b m : ℝ} (ha : |a| ≤ m) (hb : |b| ≤ m) :
    -m ≤ (co x:ℝ)*a+(si x:ℝ)*b := by
  have val : ∀ y : Digit, (co y=1 ∧ si y=0) ∨ (co y= -1 ∧ si y=0) ∨
    (co y=0 ∧ si y=1) ∨ (co y=0 ∧ si y= -1) := by decide
  rw [abs_le] at ha hb
  rcases val x with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ <;> rw [i,j] <;> norm_num <;> linarith

theorem point_floor (h : Flat v) (one : serves v false p) (two : serves v true q)
    (x : Word) : 1-3*(1-(p+q)/2) ≤ 64*v x := by
  obtain ⟨a,b,c,d,e,f⟩ := active_cap one two
  linarith only [canonical_expansion h x,single_phase (l1 x) a b,
    single_phase (l2 x) c d,single_phase (l3 x) e f]

theorem all_required (h : Flat v) (one : serves v false p) (two : serves v true q)
    (quota : 2/3 < (p+q)/2) : states v = 64 := by
  have all (x : Word) : 0 < v x := by linarith only [quota,point_floor h one two x]
  simp [states,all,Fintype.card_prod]

theorem missing_question {k : Bool} (a : serves v k p) (hp : 0 < p)
    {x : Word} (zero : v x = 0) : request k x ≠ 0 := by
  obtain ⟨_,h,w,hw,d,eq⟩ := a
  intro no
  have j := eq x
  rw [zero,no,Int.cast_zero,mul_zero] at j
  linarith only [hp,j,mul_nonneg (sub_nonneg.mpr h) (hw.nonneg x)]

def rare (x : Word) := request false x ≠ 0 ∧ request true x ≠ 0
instance decidableRare : DecidablePred rare := fun x => by unfold rare; infer_instance

set_option maxHeartbeats 2500000 in
theorem rare_form : ∀ x : Word, rare x →
    si (l1 x) = 0 ∧ co (l2 x) = 0 ∧ co (l3 x) = 0 ∧ si (l3 x) = si (l2 x) ∧
    (co (l1 x)=1 ∨ co (l1 x)= -1) ∧ (si (l2 x)=1 ∨ si (l2 x)= -1) := by decide

def pairTag (x : Word) := (co (l1 x),si (l2 x))

set_option maxHeartbeats 4500000 in
theorem rare_size : ∀ a b : Bool,
    (univ.filter fun x : Word => rare x ∧
      pairTag x = ((if a then 1 else -1),(if b then 1 else -1))).card = 2 := by decide

theorem rare_eq (h : Flat v) {x : Word} (hx : rare x) (zero : v x = 0) :
    (co (l1 x):ℝ)*a1 v + (si (l2 x):ℝ)*(b2 v+b3 v) = -1 := by
  obtain ⟨z1,z2,z3,z4,_,_⟩ := rare_form x hx
  have e := canonical_expansion h x
  rw [zero,z1,z2,z3,z4] at e
  simp only [Int.cast_zero] at e
  linarith only [e]


theorem tag_rigidity {i j k l : ℤ} {A B : ℝ}
    (hi : i=1 ∨ i= -1) (hj : j=1 ∨ j= -1)
    (hk : k=1 ∨ k= -1) (hl : l=1 ∨ l= -1)
    (a : |A| < 1) (b : |B| < 1)
    (x : (i:ℝ)*A+(j:ℝ)*B = -1) (y : (k:ℝ)*A+(l:ℝ)*B = -1) : (i,j)=(k,l) := by
  rw [abs_lt] at a b
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    first | rfl | (norm_num at x y; exfalso; linarith)

theorem intermediate_peak (h : Flat v) (one : serves v false p) (two : serves v true q)
    (quota : 1/2 < (p+q)/2) : 62 ≤ states v := by
  have hp : 0 < p := by linarith only [quota,two.2.1]
  have hq : 0 < q := by linarith only [quota,one.2.1]
  have key {x : Word} (miss : v x = 0) : rare x :=
    ⟨missing_question one hp miss,missing_question two hq miss⟩
  obtain ⟨ax,_,_,d,_,f⟩ := active_cap one two
  have A : |a1 v| < 1 := by linarith
  have B : |b2 v + b3 v| < 1 :=
    (abs_add_le _ _).trans_lt (by linarith)
  let D := univ.filter (fun x => v x = 0)
  have size : D.card ≤ 2 := by
    rcases D.eq_empty_or_nonempty with z|⟨x,hx⟩
    · rw [z,card_empty]; decide
    have x0 := (mem_filter.mp hx).2
    obtain ⟨_,_,_,_,xi,xj⟩ := rare_form x (key x0)
    have e : (univ.filter (fun y => rare y ∧ pairTag y = pairTag x)).card = 2 := by
      unfold pairTag
      rcases xi with r|r <;> rcases xj with s|s <;> rw [r,s]
      · exact rare_size true true
      · exact rare_size true false
      · exact rare_size false true
      · exact rare_size false false
    rw [← e]
    apply card_le_card
    intro y hy
    have y0 := (mem_filter.mp hy).2
    obtain ⟨_,_,_,_,yi,yj⟩ := rare_form y (key y0)
    exact mem_filter.mpr ⟨mem_univ y,key y0,
      tag_rigidity yi yj xi xj A B (rare_eq h (key y0) y0) (rare_eq h (key x0) x0)⟩
  have all : univ ⊆ (univ.filter fun x => 0 < v x) ∪ D := by
    intro x hx
    rcases (h.nonneg x).eq_or_lt with z|t
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,z.symm⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,t⟩)
  have tot := (card_le_card all).trans (card_union_le _ _)
  rw [show (univ : Finset Word).card = 64 by decide] at tot
  unfold states
  omega

end
end Release
