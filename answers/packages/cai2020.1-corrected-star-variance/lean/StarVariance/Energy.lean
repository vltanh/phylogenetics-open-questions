module
public import StarVariance.Recursion

set_option maxHeartbeats 1200000

@[expose] public section
namespace StarVariance

theorem mean_le_couple (m : ℕ) (r : ℚ) (hr : 0 ≤ r) (f : Reward) :
    avg m f ^2 ≤ couple m r f := by
  induction m generalizing f with
  | zero => simp [avg,couple,pairWalk,singleWalk,sq]
  | succ m ih =>
    rw [rank_one_step,avg_step]
    exact (ih _).trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
      ((sq_nonneg _).trans (ih _))))

lemma base_law (m : ℕ) (f : Reward) : couple m 0 f = avg m f ^2 := by
  induction m generalizing f with
  | zero => simp [avg,couple,pairWalk,singleWalk,sq]
  | succ m ih => simp [rank_one_step,avg_step,ih]

theorem first_bound (m : ℕ) (f : Reward) (s r t : ℚ) (hs : 0 ≤ s) (he : s ≤ r) :
    (r-s)/2 * (2*t*degreeOne m f - m*t^2) ≤ couple m r f - couple m s f := by
  induction m generalizing f t with
  | zero => simp [degreeOne,avg,score,zeroCounts,singleWalk,couple,pairWalk]
  | succ m ih =>
    have h₁ := ih (smooth f) t
    have ha : 0 ≤ couple m r (tilt f) - couple m s (tilt f) := by
      simpa using ih (tilt f) 0
    have hh := mean_le_couple m s hs (tilt f)
    have ht : 2*t*avg m (tilt f) - t^2 ≤ couple m s (tilt f) := by
      linarith [sq_nonneg (avg m (tilt f) - t)]
    rw [rank_one_step,rank_one_step,(score_step m f).1]
    push_cast
    linarith only [h₁, mul_nonneg (show 0 ≤ r by linarith) ha,
      mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr he)]

theorem energy_bound (m : ℕ) (f : Reward) (s r t : ℚ) (hs : 0 ≤ s) (he : s ≤ r) :
    (r^2-s^2)/4 * (2*t*degreeTwo m f - 2*m*(m-1:ℚ)*t^2) ≤
      couple m r f - couple m s f := by
  induction m generalizing f with
  | zero => simp [degreeTwo,avg,kernelTwo,score,zeroCounts,singleWalk,couple,pairWalk]
  | succ m ih =>
    have hA := ih (smooth f)
    have hB := first_bound m (tilt f) s r (2*t) hs he
    have hC := first_bound m (tilt f) 0 s (2*t) le_rfl hs
    rw [base_law] at hC
    have hD := sq_nonneg (avg m (tilt f))
    rw [rank_one_step,rank_one_step,(score_step m f).2]
    push_cast
    linarith only [hA,mul_le_mul_of_nonneg_left hB (show 0 ≤ r by linarith),
      mul_le_mul_of_nonneg_left hC (sub_nonneg.mpr he), mul_nonneg (sub_nonneg.mpr he) hD]

theorem energy_gap (m : ℕ) (hm : 0 < m) (f : Reward) (s r b : ℚ)
    (hs : 0 ≤ s) (he : s ≤ r) (hb : 0 ≤ b) (hg : m*b ≤ degreeTwo m f) :
    (r^2-s^2)/8 * b^2 ≤ couple m r f - couple m s f := by
  have hm' : 0 < (m:ℚ) := by exact_mod_cast hm
  let t := b / (2*m)
  have ht : 0 ≤ t := by unfold t; positivity
  have hid : 2 * m * t = b := by unfold t; field_simp
  have h : b^2/2 ≤ 2*t*degreeTwo m f - 2*m*(m-1:ℚ)*t^2 := by
    have hi : b^2/2 = 2*t*(m*b) - 2*m*(m:ℚ)*t^2 := by
      conv_lhs => rw [← hid]
      conv_rhs => rw [← hid]
      ring
    rw [hi]
    linarith only [mul_le_mul_of_nonneg_left hg ht, mul_nonneg hm'.le (sq_nonneg t)]
  have hq := sub_nonneg.mpr (pow_le_pow_left₀ hs he 2)
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left h hq])
    (energy_bound m f s r t hs he)

end StarVariance
