module

public import PLRDiameter.HeightDefs
public import PLRDiameter.GraftMetrics

@[expose] public section

namespace PLRDiameter.SpeciesShape

/-- The combined capacity is bounded by population size times species height.
The statement also covers an empty population. -/
theorem belowCapacity_add_occupied_le_height (S : SpeciesShape) (p : Path)
    (c : Path → Nat) :
    S.belowCapacity p c + (S.occupied p c - 1) ≤
      S.height * (S.total p c - 1) := by
  induction S generalizing p with
  | tip =>
      by_cases hc : 0 < c p <;> simp [belowCapacity, occupied, height, hc]
  | fork l r ihl ihr =>
      have hl := ihl (p ++ [false])
      have hr := ihr (p ++ [true])
      have hml := Nat.mul_le_mul_right (l.total (p ++ [false]) c - 1)
        (Nat.le_max_left l.height r.height)
      have hmr := Nat.mul_le_mul_right (r.total (p ++ [true]) c - 1)
        (Nat.le_max_right l.height r.height)
      by_cases hzleft : l.total (p ++ [false]) c = 0
      · have hkleft := (occupied_zero_iff_total_zero l (p ++ [false]) c).mpr hzleft
        have hjleft := belowCapacity_zero_of_total_zero hzleft
        simp only [belowCapacity, occupied, total_fork, height, hzleft, hkleft,
          hjleft, Nat.zero_sub, Nat.zero_add, Nat.add_mul, Nat.one_mul]
        omega
      · by_cases hzright : r.total (p ++ [true]) c = 0
        · have hkright := (occupied_zero_iff_total_zero r (p ++ [true]) c).mpr hzright
          have hjright := belowCapacity_zero_of_total_zero hzright
          simp only [belowCapacity, occupied, total_fork, height, hzright, hkright,
            hjright, Nat.zero_sub, Nat.add_zero, Nat.add_mul, Nat.one_mul]
          omega
        · have hkleft : 0 < l.occupied (p ++ [false]) c := by
            have := occupied_zero_iff_total_zero l (p ++ [false]) c
            omega
          have hkright : 0 < r.occupied (p ++ [true]) c := by
            have := occupied_zero_iff_total_zero r (p ++ [true]) c
            omega
          have hksub : l.occupied (p ++ [false]) c + r.occupied (p ++ [true]) c - 1 =
              (l.occupied (p ++ [false]) c - 1) +
              (r.occupied (p ++ [true]) c - 1) + 1 := by omega
          have hmsub : l.total (p ++ [false]) c + r.total (p ++ [true]) c - 1 =
              (l.total (p ++ [false]) c - 1) +
              (r.total (p ++ [true]) c - 1) + 1 := by omega
          simp only [belowCapacity, occupied, total_fork, height, hksub, hmsub,
            Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega

theorem height_le_leaves_sub_one (S : SpeciesShape) (p : Path) :
    S.height ≤ (S.leaves p).length - 1 := by
  induction S generalizing p with
  | tip => simp [height, leaves]
  | fork l r ihl ihr =>
      have hl := ihl (p ++ [false])
      have hr := ihr (p ++ [true])
      have hpl := List.length_pos_iff.mpr (leaves_nonempty l (p ++ [false]))
      have hpr := List.length_pos_iff.mpr (leaves_nonempty r (p ++ [true]))
      simp only [height, leaves, List.length_append]
      omega

theorem height_le_card_sub_one (S : SpeciesShape) :
    S.height ≤ S.leafSet.card - 1 := by
  rw [leafSet, List.toFinset_card_of_nodup (leaves_nodup S [])]
  exact height_le_leaves_sub_one S []

theorem caterpillar_height (n : Nat) : (caterpillar n).height = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [caterpillar, height, ih, Nat.add_comm]

theorem caterpillar_leaves_length (n : Nat) (p : Path) :
    ((caterpillar n).leaves p).length = n + 1 := by
  induction n generalizing p with
  | zero => simp [caterpillar, leaves]
  | succ n ih => simp [caterpillar, leaves, ih]

theorem caterpillar_card (n : Nat) : (caterpillar n).leafSet.card = n + 1 := by
  rw [leafSet, List.toFinset_card_of_nodup (leaves_nodup (caterpillar n) [])]
  exact caterpillar_leaves_length n []

end PLRDiameter.SpeciesShape
