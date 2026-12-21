import Tree
import Mathlib.Tactic.Choose

/-! Every admissible integer between adjacent frontier vertices is realized. -/
namespace Release
noncomputable section
open Finset

def Tight (n k u : ℕ) := ∃ r, Can n u r ∧ price n k u r = floorCost n k

theorem spread_units {a b d u : ℕ} (lo : d*a ≤ u) (hi : u ≤ d*b) :
    ∃ f : Fin d → ℕ, (∀ i, a ≤ f i ∧ f i ≤ b) ∧ ∑ i, f i = u := by
  induction d generalizing u with
  | zero =>
    have h : u = 0 := by simpa using hi
    exact ⟨fun _ => a, fun i => Fin.elim0 i, by simp [h]⟩
  | succ d ih =>
    rw [Nat.succ_mul] at lo hi
    have hab : a ≤ b := by
      by_contra! h
      have h' := Nat.mul_le_mul_left d h.le
      omega
    have hd := Nat.mul_le_mul_left d hab
    let x := max a (u-d*b)
    have hx : a ≤ x ∧ x ≤ b := by unfold x; omega
    obtain ⟨f,hf,ef⟩ := ih (u:=u-x) (by unfold x; omega) (by unfold x; omega)
    refine ⟨Fin.cons x f, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hx
      · simpa using hf j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ,ef]
      unfold x
      omega

theorem spread_trees {n k a b d u : ℕ}
    (sat : ∀ z, a ≤ z → z ≤ b → Tight n k z)
    (lo : d*a ≤ u) (hi : u ≤ d*b) :
    ∃ f : Fin d → ℕ, ∃ r : Fin d → ℝ,
      (∀ i, Can n (f i) (r i)) ∧ ∑ i, f i = u ∧
      (∑ i, price n k (f i) (r i)) = d*floorCost n k := by
  obtain ⟨f,hf,ef⟩ := spread_units lo hi
  have h := fun i => sat (f i) (hf i).1 (hf i).2
  unfold Tight at h
  choose r hr kr using h
  refine ⟨f,r,hr,ef,?_⟩
  simp only [kr,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem zero_wait {n u : ℕ}
    (ih : ∀ z, 0 ≤ z → z ≤ units n 1 → Tight n 0 z)
    (h : u ≤ 32*units n 1) : Tight (n+1) 0 u := by
  obtain ⟨f,r,tr,rfl,eq⟩ := spread_trees (d:=32) ih (by simp) h
  refine ⟨_, Can.wait tr, ?_⟩
  rw [wait_price,free_floor] at eq
  rw [free_floor,price]
  simp only [Nat.cast_ofNat] at eq
  rw [pow_succ (32:ℝ),mul_comm ((32:ℝ)^n)]
  exact eq

theorem zero_act {n u : ℕ}
    (ih : ∀ z, 0 ≤ z → z ≤ units n 1 → Tight n 0 z)
    (lo : 32^n ≤ u) (hi : u ≤ 32^n + 12*units n 1) : Tight (n+1) 0 u := by
  obtain ⟨f,r,tr,ef,eq⟩ := spread_trees (d:=12) (u:=u-32^n) ih (by simp) (by omega)
  have e : u = 32^n + ∑ i, f i + ∑ _ : Fin 40, (0 : ℕ) := by simp [ef, Nat.add_sub_of_le lo]
  rw [e]
  refine ⟨_, Can.act (v:=fun _ => 0) (s:=fun _ => 0) tr (fun _ => no_action n), ?_⟩
  rw [act_base_price,eq,free_floor,free_floor]
  simp only [price,Nat.cast_zero,Nat.cast_ofNat,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,pow_succ]
  ring

theorem unit_mono (n k : ℕ) : units n k ≤ units n (k+1) := by
  induction n generalizing k with
  | zero => simp [units]
  | succ n ih =>
    cases k with
    | zero => rw [zero_units]; exact Nat.zero_le _
    | succ k =>
      rw [units,units]
      have h := ih (k+1)
      have j := ih k
      omega

theorem positive_act {n k u : ℕ}
    (left : ∀ z, units n (k+1) ≤ z → z ≤ units n (k+2) → Tight n (k+1) z)
    (right : ∀ z, units n k ≤ z → z ≤ units n (k+1) → Tight n k z)
    (lo : units (n+1) (k+1) ≤ u) (hi : u ≤ units (n+1) (k+2)) :
    Tight (n+1) (k+1) u := by
  rw [units] at lo hi
  have h := unit_mono n k
  have j : units n (k+1) ≤ units n (k+2) := unit_mono n (k+1)
  change u ≤ 32^n+12*units n (k+2)+40*units n (k+1) at hi
  let x := max (12*units n (k+1)) (u-32^n-40*units n (k+1))
  let y := u-32^n-x
  obtain ⟨f,r,fr,ef,er⟩ := spread_trees (d:=12) (u:=x) left (by unfold x; omega)
    (by unfold x; omega)
  obtain ⟨g,s,gs,eg,es⟩ := spread_trees (d:=40) (u:=y) right (by unfold y x; omega)
    (by unfold y x; omega)
  have e : u = 32^n + ∑ i, f i + ∑ j, g j := by rw [ef,eg]; unfold y x; omega
  rw [e]
  refine ⟨_,Can.act fr gs,?_⟩
  rw [act_price,er,es,floorCost]
  norm_num

theorem integer_frontier (n k u : ℕ) (lo : units n k ≤ u) (hi : u ≤ units n (k+1)) :
    Tight n k u := by
  induction n generalizing k u with
  | zero =>
    simp only [units] at hi
    have e : u = 0 := by omega
    exact ⟨0,by rw [e]; exact .stop,by simp [e,price,floorCost]⟩
  | succ n ih =>
    cases k with
    | zero =>
      have ih0 : ∀ z, 0 ≤ z → z ≤ units n 1 → Tight n 0 z :=
        fun z _ h => ih 0 z (by rw [zero_units]; omega) h
      by_cases f : u ≤ 32*units n 1
      · exact zero_wait ih0 f
      have h : 32^n ≤ 32*units n 1+1 := by
        cases n with
        | zero => norm_num [units]
        | succ m => rw [units, pow_succ]; omega
      rw [units,zero_units] at hi
      exact zero_act ih0 (by omega) (by omega)
    | succ k => exact positive_act (ih (k+1)) (ih k) lo hi

theorem finite_optimum (n k u : ℕ) (lo : units n k ≤ u) (hi : u ≤ units n (k+1)) :
    ∃ r, Can n u r ∧ price n k u r = floorCost n k ∧
      ∀ v s, v ≤ u → Can n v s → s ≤ r := by
  obtain ⟨r,h,eq⟩ := integer_frontier n k u lo hi
  refine ⟨r,h,eq,?_⟩
  intro v s hv hs
  have h1 := tree_bound hs k
  have h2 : (v:ℝ) ≤ u := by exact_mod_cast hv
  unfold price at eq h1
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^k*(5/8) by positivity)
  linarith only [eq,h1,h2]

end
end Release
