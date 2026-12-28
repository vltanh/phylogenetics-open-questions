module

public import FilteredBinary.ClockTest
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace FilteredBinary

lemma clock_origin (q : Coordinates) (hq : Admissible q) (j : Placement)
    (hc : Clock q j) : clockTest q (X q) j := by
  have hy : 1 < fiberY q (X q) := by rw [fiberY_at_X q hq]; exact Y_gt_one q hq
  rw [← clock_test q hq _ (X_gt_one q hq) hy, fiber_at_X q hq]
  exact hc

lemma gap_falling (q : Coordinates) (hq : Admissible q) (hr : 1 < r q) (hs : 1 < s q)
    (x z : ℝ) (hxz : x < z) :
    leftGap q z < leftGap q x ∧ rightGap q z < rightGap q x := by
  have hw : fiberY q x < fiberY q z :=
    div_lt_div_of_pos_right (add_lt_add_right (mul_lt_mul_of_pos_left hxz
      (data_positive q hq).2.1) _) (data_positive q hq).2.2
  unfold leftGap rightGap
  constructor
  · linarith only [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hxz)]
  · linarith only [mul_pos (sub_pos.mpr hs) (sub_pos.mpr hw)]

lemma side_zero (q : Coordinates) (z : ℝ) (j : Placement) (hj : j ≠ .middle)
    (hc : clockTest q z j) :
    0 ≤ leftGap q z ∧ 0 ≤ rightGap q z ∧ (leftGap q z = 0 ∨ rightGap q z = 0) := by
  cases j with
  | middle => exact False.elim (hj rfl)
  | left => exact ⟨hc.2.2.1.ge, hc.2.2.2.le, .inl hc.2.2.1⟩
  | right => exact ⟨hc.2.2.2.le, hc.2.2.1.ge, .inr hc.2.2.1⟩

theorem side_clock_unique (q q' : Coordinates) (hq : Admissible q) (hq' : Admissible q')
    (i j : Placement) (hi : i ≠ .middle) (hj : j ≠ .middle)
    (hc : Clock q i) (hc' : Clock q' j)
    (he : coordinateObservation q' = coordinateObservation q) : q' = q := by
  obtain ⟨z,hz,hw,rfl⟩ := (exact_fiber q q' hq hq').1 he
  have ht := clock_origin q hq i hc
  have ha := side_zero q _ i hi ht
  have hb := side_zero q z j hj ((clock_test q hq z hz hw j).1 hc')
  rcases lt_trichotomy z (X q) with hl | hl | hl
  · have hp := gap_falling q hq ht.1 ht.2.1 _ _ hl
    rcases hb.2.2 with h | h
    · linarith only [ha.1, hp.1, h]
    · linarith only [ha.2.1, hp.2, h]
  · rw [hl, fiber_at_X q hq]
  · have hp := gap_falling q hq ht.1 ht.2.1 _ _ hl
    rcases ha.2.2 with h | h
    · linarith only [hb.1, hp.1, h]
    · linarith only [hb.2.1, hp.2, h]

lemma middle_linear (q : Coordinates) (hq : Admissible q) (z : ℝ)
    (he : leftGap q z = rightGap q z) :
    (s q - r q) * z + s q * (r q - s q) = (s q + 1) * h q := by
  unfold leftGap rightGap at he
  linear_combination s q * he - (s q - 1) * clock_line q hq z

theorem middle_clock_unique (q q' : Coordinates) (hq : Admissible q) (hq' : Admissible q')
    (hc : Clock q .middle) (hc' : Clock q' .middle)
    (he : coordinateObservation q' = coordinateObservation q) :
    q' = q ∨ FlatClock q := by
  obtain ⟨z,hz,hw,rfl⟩ := (exact_fiber q q' hq hq').1 he
  have ht := clock_origin q hq .middle hc
  have eq1 := middle_linear q hq _ ht.2.2.1
  have eq2 := middle_linear q hq _ ((clock_test q hq z hz hw .middle).1 hc').2.2.1
  have hz' : (s q - r q) * (z - X q) = 0 := by linarith only [eq1, eq2]
  rcases mul_eq_zero.mp hz' with hs | hzx
  · have hrs := sub_eq_zero.mp hs
    rw [← hrs, sub_self, zero_mul, mul_zero, add_zero] at eq1
    have hh : h q = 0 := (mul_eq_zero.mp eq1.symm).resolve_left (by linarith [ht.2.1])
    have hy := fiberY_at_X q hq
    unfold fiberY at hy
    rw [hh, zero_add, ← hrs, mul_div_cancel_left₀ _ (by linarith [ht.2.1] : s q ≠ 0)] at hy
    right
    refine ⟨hc, ?_⟩
    have eq := (div_eq_div_iff (sub_pos.mpr hq.2.1).ne'
      (sub_pos.mpr hq.2.2.2.1).ne').mp hy
    linarith only [eq]
  · left
    rw [sub_eq_zero.mp hzx, fiber_at_X q hq]

end FilteredBinary
