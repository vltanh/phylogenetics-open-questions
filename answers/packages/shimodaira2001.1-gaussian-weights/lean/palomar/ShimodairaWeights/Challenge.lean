module

public import ShimodairaWeights.Defs

@[expose] public section

set_option autoImplicit false

namespace ShimodairaWeights

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

theorem all_tie_controls_coverage {d : ℕ} (law : Measure (Scores d))
    [IsProbabilityMeasure law] (p : ℝ) (delta t : Scores d)
    (null : ∀ i, delta i ≤ 0) (calibration : p ≤ retain law (fun _ => 0) t) :
    p ≤ retain law delta t := by
  sorry

theorem independent_single_challenger {d : ℕ} (h t : Scores d) (i : Fin d) :
    retain (standardProduct d) (fun j => if j = i then h i else 0) t =
      oneChallenger h t i := by
  sorry

theorem gaussian_ratio_increases (h : ℝ) (hh : 0 < h) :
    StrictMono (ratio h) ∧ Continuous (ratio h) ∧
      Set.range (ratio h) = Set.Ioo 0 1 := by
  sorry

theorem equalized_minimax {d : ℕ} (hd : 0 < d) (p : ℝ)
    (hp : p ∈ Set.Ioo (1 / 2 : ℝ) 1) (h : Scores d) (hh : ∀ i, 0 < h i) :
    ∃ t, Equalized p h t ∧ ∀ y, OnTarget p y →
      worstChallenger h t ≤ worstChallenger h y ∧
        (worstChallenger h t = worstChallenger h y ↔ y = t) := by
  sorry

theorem equal_standardized_shifts {d : ℕ} (hd : 0 < d) (p h : ℝ)
    (hp : p ∈ Set.Ioo (1 / 2 : ℝ) 1) (hh : 0 < h) :
    ∃ k, (normalCDF k) ^ d = p ∧
      ∀ t : Scores d, OnTarget p t →
        worstChallenger (fun _ : Fin d => h) (fun _ => k) ≤ worstChallenger (fun _ => h) t ∧
          (worstChallenger (fun _ : Fin d => h) (fun _ => k) =
            worstChallenger (fun _ => h) t ↔ t = fun _ => k) := by
  sorry

theorem limiting_size_reverses (a b z k p q : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hk : 0 < k) (hzk : z < k)
    (hp : normalCDF z = p) (hq : normalCDF k = q) (hpq : q * q = p) :
    q * normalCDF (k - a) + q * normalCDF (k + a) + p < p + p + p ∧
      normalCDF (z - b) + normalCDF (z - b) + normalCDF (z + b) <
        q * normalCDF (k - b) + q * normalCDF (k - b) + normalCDF (z + b) := by
  sorry

theorem grid_coverage_and_risk {d : ℕ} (law : Measure (Scores d))
    [IsProbabilityMeasure law] (margins : NormalMargins law) (p : ℝ)
    (hp : p ∈ Set.Ioo (1 / 2 : ℝ) 1) (design : Finset (Scores d)) (hne : design.Nonempty)
    (bins : ℕ) (hb : 0 < bins) :
    ∃ v, OnGrid p bins v ∧ MarginalFeasible law p v ∧
      (∀ u, OnGrid p bins u → MarginalFeasible law p u →
        designRisk law design v ≤ designRisk law design u) ∧
      ∀ u, MarginalFeasible law p u →
        designRisk law design v ≤ designRisk law design u +
          Real.sqrt ((1 - p) / (bins : ℝ)) * gridConstant design := by
  sorry

theorem finite_cutoffs_approximate {d : ℕ} (law : Measure (Scores d))
    [IsProbabilityMeasure law] (margins : NormalMargins law)
    (full : ∀ s : Set (Scores d), IsOpen s → s.Nonempty → 0 < law s)
    (p : ℝ) (hp : p ∈ Set.Ioo (1 / 2 : ℝ) 1) (design : Finset (Scores d))
    (hne : design.Nonempty) (u : Scores d) (h : MarginalFeasible law p u)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ v, MarginalFeasible law p v ∧ (∀ i, v i < 1) ∧
      |designRisk law design v - designRisk law design u| < eps := by
  sorry

end ShimodairaWeights
