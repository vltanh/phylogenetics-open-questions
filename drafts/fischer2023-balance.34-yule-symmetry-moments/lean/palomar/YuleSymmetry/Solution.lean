module
public import YuleSymmetry.Main
public noncomputable section
namespace YuleSymmetryChallenge
open YuleSymmetry Filter Topology
open scoped BigOperators

theorem total_histories (n : ℕ) (hn : 0 < n) : (histories n).length = (n-1).factorial := by
  apply YuleSymmetry.total_histories <;> assumption

theorem recurrence (q n k : ℕ) (hq : 0 < q) (hn : 2 ≤ n) :
    mass q n k = step mass q n k := by
  apply YuleSymmetry.recurrence <;> assumption

theorem exact_eval (fuel q n k : ℕ) (hq : 0 < q) (hn : 0 < n) (hf : n ≤ fuel) :
    eval fuel q n k = mass q n k := by
  apply YuleSymmetry.exact_eval <;> assumption

theorem finite_moments (n : ℕ) (hn : 0 < n) :
    row n 0 = (n-1).factorial ∧
    muN n = (n : ℝ) - 1 - row n 1 / row n 0 ∧
    varN n = (row n 2 * row n 0 - (row n 1)^2) / (row n 0)^2 := by
  apply YuleSymmetry.finite_moments <;> assumption

theorem costs (N : ℕ) : weightedVisits 0 N ≤ 3*N^2 := by
  apply YuleSymmetry.costs <;> assumption

theorem entry_bound (q n k d : ℕ) (hn : 1 ≤ n) (hk : k ≤ d) :
    0 ≤ mass q n k ∧ mass q n k ≤ (4:ℤ)^(n-1) * ((n-1).factorial:ℤ)^q * (n:ℤ)^d := by
  apply YuleSymmetry.entry_bound <;> assumption

theorem finite_mean (n : ℕ) (hn : 2 ≤ n) :
    muN n = (n:ℝ)-1-rootToll n - (n:ℝ) * ∑ k ∈ Finset.Ico 2 n, meanTerm k := by
  apply YuleSymmetry.finite_mean <;> assumption

theorem mean_slope_enclosure :
    (3795493 : ℝ)/10^7 < symSlope ∧ symSlope < (3795646 : ℝ)/10^7 := by
  apply YuleSymmetry.mean_slope_enclosure <;> assumption

theorem mean_error (n : ℕ) (hn : 2 ≤ n) :
    |muN n - ((1-symSlope)*(n:ℝ)-1)| ≤ 2/((n:ℝ)-1) := by
  apply YuleSymmetry.mean_error <;> assumption

theorem protected_variance (n : ℕ) (hn : 4 ≤ n) :
    (8/9 : ℝ) * yule n (fun t => (t.protectedFour : ℝ)) ≤ varN n := by
  apply YuleSymmetry.protected_variance <;> assumption

theorem fluctuations :
    ∃ v : ℝ, 68/945 ≤ v ∧ Tendsto (fun n : ℕ => varN n / n) atTop (𝓝 v) ∧
      ∀ x : ℝ, Tendsto (fun n : ℕ => yule n (fun t =>
        if ((sni t : ℝ) - muN n) / Real.sqrt (v*n) ≤ x then 1 else 0)) atTop (𝓝 (normalCDF x)) := by
  apply YuleSymmetry.fluctuations <;> assumption

theorem model_classification :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, yuleError n ≤ C/n ∧ pdaError n ≤ C/n := by
  apply YuleSymmetry.model_classification <;> assumption
end YuleSymmetryChallenge
