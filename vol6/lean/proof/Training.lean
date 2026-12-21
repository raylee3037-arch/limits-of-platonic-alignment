import Gradient
import BasinCost

/-! A non-vacuous branch of actual gradient descent. The learning rate is
computed at the current iterate, with no constraints on the head weights. -/
namespace Stable
noncomputable section
open Filter Topology
variable {x : Scaled} {t : ℝ}

theorem scaled_grad (h : Basin x) (ht : t^2 = 2) (tp : 0 < t) :
    gradient t (decode x) =
    ⟨x.s*x.A*changeA x,x.s*changeC x,-x.s^3*changeQ x,x.l⟩ := by
  rw [gradient_eq ht (basin_zone h ht tp),formula,rad_eq h]
  have sp := h.pos
  have bp : 0 < x.b := by linarith [h.radial]
  dsimp only [decode]
  rw [err_eq h]
  ext <;> dsimp only [changeA,changeC,changeQ]
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

theorem descent_eq (h : Basin x) (ht : t^2 = 2) (tp : 0 < t) :
    descent t (decode x) = decode (advance x) := by
  have sp := h.pos
  have pp : 0 < growthQ x := by linarith [(growthQ_bounds h).1]
  have step : 1/(100*(1+(1/x.s)^2)) = gainK x*x.s^2 := by
    unfold gainK
    field_simp
    ring
  have q : 1/(advance x).s = growthQ x/x.s := by
    dsimp only [advance]
    field_simp
  rw [descent,scaled_grad h ht tp]
  dsimp only [decode]
  rw [step,advance_a_code h,advance_c_code h,q]
  ext <;> dsimp only [shrinkA,rawC,growthQ,advance]
  · ring
  · ring
  · field_simp
    ring
  ring

theorem train_eq (h : Basin x) (ht : t^2 = 2) (tp : 0 < t) (n : ℕ) :
    train t (decode x) n = decode (advanceN x n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [train,ih,descent_eq (basin_all h n) ht tp,advanceN]

theorem train_rates (h : Basin x) (ht : t^2 = 2) (tp : 0 < t) (n : ℕ) :
    let p := train t (decode x) n
    zone t p ∧ 0 ≤ objective t p ∧ (n:ℝ)*(objective t p)^3 ≤ 320 ∧
    1.95 ≤ D p.a ∧ D p.a ≤ 2 ∧ (n:ℝ)*(2-D p.a)^2 ≤ 1440 ∧
    (decode x).q^6+n/40 ≤ p.q^6 := by
  rw [train_eq h ht tp]
  have a := basin_all h n
  have b := far_sign a
  have c := finite_rates h ht tp n
  exact ⟨basin_zone a ht tp,(small_cost a ht tp).1,c.1,b.1,b.2.1,c.2,growth_all h n⟩

theorem squeeze_power (f : ℕ → ℝ) (c M : ℝ) (m : ℕ)
    (r : ∀ n : ℕ, (n:ℝ)*(dist (f n) c)^m ≤ M) : Tendsto f atTop (𝓝 c) := by
  refine Metric.tendsto_atTop.mpr fun ε p => ?_
  obtain ⟨N,hN⟩ := exists_nat_gt (M/ε^m)
  have l := (div_lt_iff₀ (pow_pos p m)).mp hN
  refine ⟨N,fun n hn => ?_⟩
  by_contra! k
  have u := mul_le_mul (Nat.cast_le.mpr hn : (N:ℝ) ≤ n)
    (pow_le_pow_left₀ p.le k m) (by positivity) (by positivity)
  exact (not_lt_of_ge (u.trans (r n))) l

theorem gd_escape (h : Basin x) (ht : t^2 = 2) (tp : 0 < t) :
    Tendsto (fun n => objective t (train t (decode x) n)) atTop (𝓝 0) ∧
    Tendsto (fun n => D (train t (decode x) n).a) atTop (𝓝 2) ∧
    Tendsto (fun n => (train t (decode x) n).q) atTop atTop := by
  refine ⟨squeeze_power _ _ 320 3 ?_,squeeze_power _ _ 1440 2 ?_,?_⟩
  · intro n
    obtain ⟨_,p,r,_⟩ := train_rates h ht tp n
    rw [Real.dist_eq,sub_zero,abs_of_nonneg p]
    exact r
  · intro n
    obtain ⟨_,_,_,_,u,r,_⟩ := train_rates h ht tp n
    rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr u)]
    exact r
  refine tendsto_atTop.mpr fun b => ?_
  obtain ⟨N,k⟩ := exists_nat_gt (40*b^6)
  refine eventually_atTop.2 ⟨N,fun n hn => ?_⟩
  rw [train_eq h ht tp]
  have s := (basin_all h n).pos
  change b ≤ 1/(advanceN x n).s
  by_contra! hb
  have hbn := pow_le_pow_left₀ (show 0 ≤ 1/(advanceN x n).s by positivity) hb.le 6
  linarith only [k,hbn,growth_all h n,(Nat.cast_le.mpr hn : (N:ℝ) ≤ n),
    show 0 ≤ (1/x.s)^6 by positivity]

theorem actual_seed {t : ℝ} (ht : t^2 = 2) (tp : 0 < t) :
    let p : Position := ⟨0.012,0.16,6,0.08⟩
    Tendsto (fun n => objective t (train t p n)) atTop (𝓝 0) ∧
    Tendsto (fun n => D (train t p n).a) atTop (𝓝 2) ∧
    Tendsto (fun n => (train t p n).q) atTop atTop := by
  have k := gd_escape seed_basin.1 ht tp
  rwa [seed_basin.2] at k

end
end Stable
