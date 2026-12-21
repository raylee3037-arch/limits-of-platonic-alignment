import Capacity

/-! Four exact primal/dual matches. x, y, z are row-family probabilities
divided by the common normalizer L. The individual word weights are 1,a,b. -/
namespace Release

structure Plan (r L a b x y z : ℝ) : Prop where
  pos : 0 < L ∧ 0 < a ∧ 0 < b
  cap : a ≤ 1 ∧ b ≤ 1
  dual : 2*a+2*b ≤ L ∧ 1+2*a ≤ L ∧ 1+2*b ≤ L
  primal : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z
  total : L*(x+y+z) = 1-r
  cover : y+z ≤ 3/8 ∧ 2*a*(x+y) ≤ 1/4 ∧ 2*b*(x+z) ≤ 3/8
  rows : (x=0 ∨ 2*a+2*b=L) ∧ (y=0 ∨ 1+2*a=L) ∧ (z=0 ∨ 1+2*b=L)
  words : (a=1 ∨ 2*a*(x+y)=1/4) ∧ (b=1 ∨ 2*b*(x+z)=3/8)

theorem segment_one {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1/4) :
    Plan r 2 (1/2) (1/2) ((1/4+r)/2) ((1/4-r)/2) ((1/2-r)/2) := by
  constructor
  · norm_num
  · norm_num
  · norm_num
  · exact ⟨by linarith,by linarith,by linarith⟩
  · linarith
  · exact ⟨by linarith,by linarith,by linarith⟩
  · exact ⟨.inr (by norm_num),.inr (by norm_num),.inr (by norm_num)⟩
  · exact ⟨.inr (by linarith),.inr (by linarith)⟩

theorem segment_two_aux {r b : ℝ} (lo : 1/4 ≤ r) (hi : r ≤ 3/8)
    (eq : 2*b*(5/8-r)=3/8) :
    Plan r (1+2*b) (1/2) b (1/4) 0 (3/8-r) := by
  have l : 1/2 ≤ b := by
    by_contra! h
    nlinarith only [eq,mul_lt_mul_of_pos_right h (show 0 < 5/8-r by linarith),lo]
  have u : b ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ b by linarith)]
  constructor
  · exact ⟨by linarith, by norm_num, by linarith⟩
  · exact ⟨by norm_num,u⟩
  · exact ⟨by linarith,by linarith,by linarith⟩
  · exact ⟨by norm_num,le_rfl,by linarith⟩
  · linarith
  · exact ⟨by linarith,by linarith,by linarith⟩
  · exact ⟨.inr (by ring),.inl rfl,.inr rfl⟩
  · exact ⟨.inr (by norm_num),.inr (by linarith)⟩

theorem segment_two {r : ℝ} (lo : 1/4 ≤ r) (hi : r ≤ 3/8) :
    let b := (3/8)/(2*(5/8-r))
    Plan r (1+2*b) (1/2) b (1/4) 0 (3/8-r) := by
  apply segment_two_aux lo hi
  have h : 0 < 5/8-r := by linarith
  field_simp
  exact div_self (by linarith)

theorem segment_three_aux {r a : ℝ} (lo : 3/8 ≤ r) (hi : r ≤ 1/2)
    (eq : a*(3/4-r)=1/4) :
    Plan r (2*a+2) a 1 ((3/4-r)/2) 0 0 := by
  have l : 1/2 ≤ a := by
    by_contra! h
    nlinarith only [eq,mul_lt_mul_of_pos_right h (show 0 < 3/4-r by linarith),lo]
  have u : a ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ a by linarith)]
  constructor
  · exact ⟨by linarith, by linarith, by norm_num⟩
  · exact ⟨u,le_rfl⟩
  · exact ⟨by linarith,by linarith,by linarith⟩
  · exact ⟨by linarith,le_rfl,le_rfl⟩
  · linarith
  · exact ⟨by linarith,by linarith,by linarith⟩
  · exact ⟨.inr (by ring),.inl rfl,.inl rfl⟩
  · exact ⟨.inr (by linarith),.inl rfl⟩

theorem segment_three {r : ℝ} (lo : 3/8 ≤ r) (hi : r ≤ 1/2) :
    let a := (1/4)/(3/4-r)
    Plan r (2*a+2) a 1 ((3/4-r)/2) 0 0 := by
  apply segment_three_aux lo hi
  exact div_mul_cancel₀ _ (show (3/4:ℝ)-r ≠ 0 by linarith)

theorem segment_four {r : ℝ} (lo : 1/2 ≤ r) (hi : r ≤ 1) :
    Plan r 4 1 1 ((1-r)/4) 0 0 := by
  constructor
  · norm_num
  · norm_num
  · norm_num
  · exact ⟨by linarith,le_rfl,le_rfl⟩
  · linarith
  · exact ⟨by linarith,by linarith,by linarith⟩
  · exact ⟨.inr (by norm_num),.inl rfl,.inl rfl⟩
  · exact ⟨.inl rfl,.inl rfl⟩

theorem all_rates {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1) :
    ∃ L a b x y z, Plan r L a b x y z := by
  rcases le_total r (1/4) with h|h
  · exact ⟨_,_,_,_,_,_,segment_one lo h⟩
  rcases le_total r (3/8) with j|j
  · exact ⟨_,_,_,_,_,_,segment_two h j⟩
  rcases le_total r (1/2) with k|k
  · exact ⟨_,_,_,_,_,_,segment_three j k⟩
  exact ⟨_,_,_,_,_,_,segment_four k hi⟩

end Release
