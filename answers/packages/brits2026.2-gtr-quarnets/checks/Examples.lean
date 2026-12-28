module

import GTRQuarnets
import Mathlib.Tactic.NormNum

open GTRQuarnets

/-- Pair-product ties can occur with strictly attenuating edges. -/
example : (17 / 16 : ℝ) * (512 / 527) * (31 / 32) = 1 := by norm_num

example : let s := middleScores (3 / 5) (4 / 7) (1 / 3) (1 / 6)
          s.2.1 < s.1 ∧ s.2.1 < s.2.2 :=
  four_cycle_middle_strict _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

example : ((1 / 7 : ℝ) * (7 / 10)) = (4 / 25) * (1 + 1 / 4) / 2 ∧
    (7 / 10 : ℝ)^2 * (1 + (1 / 7)^2) / 2 = 1 / 4 ∧
    (1 / 7 : ℝ) * (7 / 10)^2 * (1 + 1 / 7) / 2 = (4 / 25) * (1 / 4) := by norm_num

example (f g h : Fin 4 → ℝ) :
    F81.theta (fun _ => 1 / 4) f g h (1 / 7) (7 / 10) =
      F81.triangle (fun _ => 1 / 4) f g h (1 / 4) (4 / 25) := by
  exact f81_collision (by norm_num) f g h

example (p q : Triangle 3) (pb : p.bounded) (b : Spectrum 3)
    (hb : ∀ k, b k ≤ 1) (tie : ∀ k, p.Z k * b k * q.U k = 1)
    (pi : Fin 4 → ℝ) (phi : Mode 3 → Fin 4 → ℝ) (h : stationaryBasis pi phi) :
    ¬ Across (join (p.norm (productMoment pi phi)) (q.side (productMoment pi phi) true)) :=
  (double_triangle_separation (by decide) h p q pb true b hb tie).1
