import B2Variance.Main

/-! Complete manually audited draft solutions; kernel and Comparator not run. -/

namespace B2VarianceChallenge

open B2Variance
open PowerSeries

theorem growth_moments (t : Tree) :
    total (grow t) entropy = (leaves t : ℚ) * entropy t + 1 ∧
    total (grow t) collision = ((leaves t : ℚ) - 1 / 2) * collision t ∧
    total (grow t) (fun u => entropy u ^ 2) =
      (leaves t : ℚ) * entropy t ^ 2 + 2 * entropy t + collision t := by
  exact B2Variance.growth_moments t

theorem yule_mean (n : ℕ) : yule n entropy = B2Variance.harmonic n := by
  exact B2Variance.yule_mean n

theorem yule_collision (n : ℕ) : yule n collision = centralFactor n := by
  exact B2Variance.yule_collision n

theorem yule_variance (n : ℕ) :
    variance (yule n) = 2 - 2 * centralFactor n - harmonic2 n := by
  exact B2Variance.yule_variance n

theorem shapes_nodup (n : ℕ) : (shapes n).Nodup := by
  exact B2Variance.shapes_nodup n

theorem uniform_root_split (n : ℕ) (f : Tree → ℚ) :
    uniform (n + 1) f = ∑ i : Fin (n + 1),
      ((catalan i.val : ℚ) * catalan (n - i.val) / catalan (n + 1)) *
        uniform i.val (fun a => uniform (n - i.val) (fun b => f (.fork a b))) := by
  exact B2Variance.uniform_root_split n f

theorem pdaSplit_catalan (a b : ℕ) :
    pdaSplit a b = (catalan a : ℚ) * catalan b / catalan (a + b + 1) := by
  exact B2Variance.pdaSplit_catalan a b

theorem pda_eq_uniform (n : ℕ) (f : Tree → ℚ) : pda n f = uniform n f := by
  exact B2Variance.pda_eq_uniform n f

theorem square_series_closed :
    X * squareSeries = branchSeries + 4 - countSeries + countSeries ^ 2 - 4 * dSeries := by
  exact B2Variance.square_series_closed

theorem dRec_eq_closed (n : ℕ) : dRec n = dClosed n := by
  exact B2Variance.dRec_eq_closed n

theorem pda_mean (n : ℕ) : pda n entropy = 3 * n / (n + 2 : ℚ) := by
  exact B2Variance.pda_mean n

theorem pda_variance (n : ℕ) :
    variance (pda n) =
      2 * (2 * n + 1 : ℚ) * ((n : ℚ) ^ 2 + 5 * n + 12) /
        ((n + 2 : ℚ) ^ 2 * (n + 3)) - 4 * dClosed (n + 1) / (catalan n : ℚ) := by
  exact B2Variance.pda_variance n

theorem pda_variance_step (n : ℕ) :
    variance (pda (n + 1)) =
      ((n : ℚ) - 1) * (n : ℚ) ^ 2 * (n + 1) /
        (2 * (n + 2 : ℚ) * (n + 3) ^ 2 * (n + 4)) -
      (n + 2 : ℚ) / (4 * (2 * n + 1)) * variance (pda n) := by
  exact B2Variance.pda_variance_step n
theorem entropy_iso {a b : Tree} (h : Iso a b) : entropy a = entropy b := by
  exact B2Variance.entropy_iso h

end B2VarianceChallenge
