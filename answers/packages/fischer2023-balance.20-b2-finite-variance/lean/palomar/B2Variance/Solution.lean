module

public import B2Variance.Main

@[expose] public section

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

theorem central_lower (k : ℕ) :
    (63 / 256 : ℚ) * 11 / (k + 11 : ℚ) ≤ centralFactor (k + 5) := by
  exact B2Variance.central_lower k

theorem harmonic2_lower (k : ℕ) :
    (5269 / 3600 : ℚ) + (1 / 6 - 1 / (k + 6 : ℚ)) ≤ harmonic2 (k + 5) := by
  exact B2Variance.harmonic2_lower k

theorem yule_envelope (k : ℕ) :
    variance (yule (k + 5)) ≤
      2 - 2 * ((63 / 256 : ℚ) * 11 / (k + 11 : ℚ)) -
       (5269 / 3600 + (1 / 6 - 1 / (k + 6 : ℚ))) := by
  exact B2Variance.yule_envelope k

theorem pda_exceeds_yule (k : ℕ) :
    variance (yule (k + 5)) < variance (pda (k + 5)) := by
  exact B2Variance.pda_exceeds_yule k

theorem variance_crossing (n : ℕ) :
    (n ≤ 2 → variance (yule n) = variance (pda n)) ∧
    (3 ≤ n → n ≤ 4 → variance (pda n) < variance (yule n)) ∧
    (5 ≤ n → variance (yule n) < variance (pda n)) := by
  exact B2Variance.variance_crossing n

theorem yule_strict (k : ℕ) :
    variance (yule (k + 2)) < variance (yule (k + 3)) := by
  exact B2Variance.yule_strict k

theorem pda_strict (k : ℕ) :
    variance (pda (k + 2)) < variance (pda (k + 3)) := by
  exact B2Variance.pda_strict k

end B2VarianceChallenge
