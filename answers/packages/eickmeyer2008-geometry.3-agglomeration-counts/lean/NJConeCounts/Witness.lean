import NJConeCounts.Defs

namespace NJConeCounts

theorem lift_ab_slope (n t M S : ℚ) :
    qLiftAB n t M S = qLiftAB n t 0 S - 2 * n * M := by
  simp [qLiftAB]; ring

theorem lift_share_slope (n t M S z R : ℚ) :
    qLiftAK n t M S z R = qLiftAK n t 0 S z R - 2 * M := by
  simp [qLiftAK]; ring

theorem lift_disjoint_slope (n t M z z' R R' d : ℚ) :
    qLiftKL n t M z z' R R' d = qLiftKL n t 0 z z' R R' d - 4 * M := by
  simp [qLiftKL]; ring

/-- The lifted pair reduces to the old data plus a pendant shift at z. -/
theorem lift_reduction (z t M : ℚ) :
    ((z + t + M) + (z + t + M) - 2 * t) / 2 = z + M := by ring

/-- Pendant shifts add the same scalar to every Q entry. -/
theorem q_shift (r d rowi rowj si sj total : ℚ) :
    (r - 2) * (d + si + sj) - (rowi + (r - 2) * si + total) -
      (rowj + (r - 2) * sj + total) =
        (r - 2) * d - rowi - rowj - 2 * total := by ring

/-- A computable gap certificate: M=1+B suffices whenever the slope gap is ≥2. -/
theorem lift_positive_gap (chosen other B slope : ℚ)
    (hc : |chosen| ≤ B) (ho : |other| ≤ B) (hs : 2 ≤ slope) :
    0 < other - chosen + slope * (1 + B) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg chosen) hc
  have hc' : chosen ≤ B := (abs_le.mp hc).2
  have ho' : -B ≤ other := (abs_le.mp ho).1
  have hmul : 2 * (1 + B) ≤ slope * (1 + B) :=
    mul_le_mul_of_nonneg_right hs (by linarith)
  linarith

/-- At ≥5 active nodes every competitor has a strictly smaller M slope. -/
theorem lift_unique_ab (n t S z R z' R' d B : ℚ) (hn : 3 ≤ n)
    (hab : |qLiftAB n t 0 S| ≤ B)
    (hak : |qLiftAK n t 0 S z R| ≤ B)
    (hkl : |qLiftKL n t 0 z z' R R' d| ≤ B) :
    qLiftAB n t (1 + B) S < qLiftAK n t (1 + B) S z R ∧
    qLiftAB n t (1 + B) S < qLiftKL n t (1 + B) z z' R R' d := by
  have h1 := lift_positive_gap _ _ B (2 * n - 2) hab hak (by linarith)
  have h2 := lift_positive_gap _ _ B (2 * n - 4) hab hkl (by linarith)
  simp only [lift_ab_slope n t (1 + B) S,
    lift_share_slope n t (1 + B) S z R,
    lift_disjoint_slope n t (1 + B) z z' R R' d]
  constructor <;> nlinarith

/-- The permanent complementary-pair tie at four active taxa. -/
theorem four_pair_tie (ab ac ad bc bd cd : ℚ) :
    2 * ab - (ab + ac + ad) - (ab + bc + bd) =
      2 * cd - (ac + bc + cd) - (ad + bd + cd) := by ring

/-- The lift preserves each inherited triangle and the new a,b triangle. -/
theorem lift_triangles (zi zj dij t M : ℚ)
    (hzi : 0 < zi) (hzj : 0 < zj) (ht : 0 < t) (hM : 0 ≤ M)
    (h1 : dij < zi + zj) (h2 : zj < zi + dij) (h3 : zi < zj + dij) :
    0 < zi + t + M ∧
    dij < (zi + t + M) + (zj + t + M) ∧
    zj + t + M < (zi + t + M) + dij ∧
    zi + t + M < (zj + t + M) + dij ∧
    2 * t < (zi + t + M) + (zi + t + M) ∧
    zi + t + M < 2 * t + (zi + t + M) := by
  (repeat' apply And.intro) <;> linarith

end NJConeCounts
