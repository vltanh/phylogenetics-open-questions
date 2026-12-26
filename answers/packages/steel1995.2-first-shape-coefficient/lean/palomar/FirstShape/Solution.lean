import FirstShape.Main

namespace FirstShapeChallenge
open FirstShape

theorem profile_invariant (x : ℚ) (t : Shape) : Invariant x t := by
  exact FirstShape.profile_invariant x t

theorem stats_n (t : Shape) : (stats t).n = (t.leaves : ℚ) := by
  exact FirstShape.stats_n t

theorem stats_c (t : Shape) : (stats t).c = (t.rootedCherries : ℚ) := by
  exact FirstShape.stats_c t

theorem large_stats (t : Shape) (ht : Large t) :
    (stats t).i = 1 ∧ (stats t).i - (stats t).s + (stats t).h = 0 ∧
      (stats t).c + 2 - (stats t).s = (t.cherries : ℚ) := by
  exact FirstShape.large_stats t ht

theorem corrected_count (r : ℚ) (t : Shape) :
    thirdCount r t = r * correctedThird (r - 1) (stats t) := by
  exact FirstShape.corrected_count r t

theorem first_count_formula (r : ℚ) (t : Shape) :
    firstCount r t = r * (r - 1) * (2 * ((t.leaves : ℚ) + 1) - 3) := by
  exact FirstShape.first_count_formula r t

theorem second_count_formula (r : ℚ) (t : Shape) (ht : Large t) :
    secondCount r t = closedSecond r ((t.leaves : ℚ) + 1) := by
  exact FirstShape.second_count_formula r t ht

theorem third_count_formula (r : ℚ) (t : Shape) (ht : Large t) :
    thirdCount r t = r * closedThird (r - 1) ((t.leaves : ℚ) + 1)
      (t.cherries : ℚ) := by
  exact FirstShape.third_count_formula r t ht

theorem third_difference (r : ℚ) (a b : Shape) (ha : Large a) (hb : Large b)
    (hn : a.leaves = b.leaves) :
    thirdCount r a - thirdCount r b =
      -2 * r * (r - 1) * (r - 2) * ((a.cherries : ℚ) - (b.cherries : ℚ)) := by
  exact FirstShape.third_difference r a b ha hb hn

theorem third_identifies_cherries (r : ℚ) (hr : 2 < r) (a b : Shape)
    (ha : Large a) (hb : Large b) (hn : a.leaves = b.leaves) :
    thirdCount r a = thirdCount r b ↔ a.cherries = b.cherries := by
  exact FirstShape.third_identifies_cherries r hr a b ha hb hn

theorem third_order (r : ℚ) (hr : 2 < r) (a b : Shape)
    (ha : Large a) (hb : Large b) (hn : a.leaves = b.leaves) :
    thirdCount r a ≤ thirdCount r b ↔ b.cherries ≤ a.cherries := by
  exact FirstShape.third_order r hr a b ha hb hn

theorem four_state_formula (t : Shape) (ht : Large t) :
    thirdCount 4 t = 24 * (6 * ((t.leaves : ℚ) + 1) ^ 3 -
      63 * ((t.leaves : ℚ) + 1) ^ 2 + 220 * ((t.leaves : ℚ) + 1) - 251 -
      2 * (t.cherries : ℚ)) := by
  exact FirstShape.four_state_formula t ht

end FirstShapeChallenge
