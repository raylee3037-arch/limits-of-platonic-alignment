import AngleSum
import Before

/-! Each system lists first its stronger request. d is the squared sine
of the allowed angle. L x is the squared sine for symmetric strength
squared x. Transfer the peak and mean angle inequalities to a single
symmetric intensity meeting both tolerances. -/
namespace Relations
noncomputable section

structure ReadingPair (L : ℝ → ℝ) (d : ℝ) where
  r : ℝ
  s : ℝ
  p : ℝ
  q : ℝ
  bounded : r^2 ≤ 1
  ordered : s^2 ≤ r^2
  orderedSignal : s*q ≤ r*p
  floor : 1/3 ≤ (r^2+s^2)/2
  peak : L (r^2) ≤ p^2
  mean : L ((r^2+s^2)/2) ≤ (p^2+q^2)/2
  first : p^2 ≤ d
  second : q^2 ≤ d

variable {L : ℝ → ℝ} {d τ : ℝ}

def BothTolerances (L : ℝ → ℝ) (d τ : ℝ) :=
  ∃ z : ℝ, 1/3 ≤ z ∧ z ≤ 1 ∧ L z ≤ d ∧ 2*(1-z)*L z ≤ τ

def highPrice (a : ReadingPair L d) := (1-a.r^2)*a.p^2
def meanPrice (a : ReadingPair L d) :=
  (1-(a.r^2+a.s^2)/2)*(a.p^2+a.q^2)/2

theorem high_reading (a : ReadingPair L d) (h : 2*highPrice a ≤ τ) :
    BothTolerances L d τ := by
  refine ⟨a.r^2,by linarith only [a.floor,a.ordered],a.bounded,a.peak.trans a.first,?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left a.peak (sub_nonneg.mpr a.bounded)) (by norm_num : (0:ℝ) ≤ 2)).trans h

theorem mean_reading (a : ReadingPair L d) (h : 2*meanPrice a ≤ τ) :
    BothTolerances L d τ := by
  have c : (a.r^2+a.s^2)/2 ≤ 1 := by linarith only [a.ordered,a.bounded]
  refine ⟨_,a.floor,c, a.mean.trans (by linarith only [a.first,a.second]),?_⟩
  unfold meanPrice at h
  linarith only [h,mul_le_mul_of_nonneg_left a.mean (sub_nonneg.mpr c)]

theorem two_writers (a b : ReadingPair L d)
    (h : a.p^2+b.p^2-2*a.r*a.p*b.r*b.p ≤ τ ∨
      (a.p^2+b.q^2-2*a.r*a.p*b.s*b.q ≤ τ ∧
       a.q^2+b.p^2-2*a.s*a.q*b.r*b.p ≤ τ)) :
    BothTolerances L d τ := by
  rcases h with s|⟨x,y⟩
  · have k : highPrice a+highPrice b ≤ τ := by
      unfold highPrice
      linarith only [s,sq_nonneg (a.r*a.p-b.r*b.p)]
    rcases le_total (highPrice a) (highPrice b) with u|u
    · exact high_reading a (by linarith only [u,k])
    · exact high_reading b (by linarith only [u,k])
  · have z := opposite_cost (mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr a.orderedSignal) (sub_nonpos.mpr b.orderedSignal)) x y
    have k : meanPrice a + meanPrice b ≤ τ := by
      unfold meanPrice
      linarith only [z]
    rcases le_total (meanPrice a) (meanPrice b) with u|u
    · exact mean_reading a (by linarith only [u,k])
    · exact mean_reading b (by linarith only [u,k])

end
end Relations
