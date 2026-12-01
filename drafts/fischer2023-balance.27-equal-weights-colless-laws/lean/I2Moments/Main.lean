module
public import I2Moments.Defs

public noncomputable section
namespace I2Moments
open Filter Topology
open scoped BigOperators

theorem finiteMean (M : Model) (n : ℕ) (hn : 3≤n) : mean M n = cladeSum M n (rootMean M) / (n-2 : ℕ) := by
  sorry

theorem finiteVariance (M : Model) (n : ℕ) (hn : 3≤n) : variance M n = cladeSum M n (rootVariance M) / ((n-2 : ℕ) : ℝ)^2 := by
  sorry

theorem small (M : Model) (n : ℕ) (hn : 1≤n ∧ n≤2) : mean M n=0 ∧ variance M n=0 := by
  sorry

theorem fourLeafBound (n : ℕ) (hn : 4≤n) : (4/45 : ℝ)*n ≤ ((n-2 : ℕ) : ℝ)^2 * variance .yule n ∧ (1/20 : ℝ)*n ≤ ((n-2 : ℕ) : ℝ)^2 * variance .uniform n := by
  sorry

theorem yuleRootMean (k : ℕ) (hk : 3≤k) : rootMean .yule k = ((k/2 : ℕ) : ℝ)/(2*(k/2)-1 : ℕ) := by
  sorry

theorem limitingMean (M : Model) : Tendsto (fun n : ℕ => Real.sqrt n*(mean M n-alpha M)) atTop (𝓝 0) := by
  sorry

theorem limitingLaw (M : Model) : ∃ v : ℝ, (match M with | .yule => (4/45 : ℝ) | .uniform => 1/20) ≤ v ∧ (M = .yule → v=yuleSigmaSq) ∧ Tendsto (fun n : ℕ => (n : ℝ)*variance M n) atTop (𝓝 v) ∧ ∀ x : ℝ, Tendsto (fun n => scaledCDF M n x) atTop (𝓝 (normalCDF (x/Real.sqrt v))) := by
  sorry

theorem differentCenters : alpha .yule < 1/2 ∧ (97/192 : ℝ) ≤ alpha .uniform := by
  sorry

theorem thresholdError (M : Model) : ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, error M n ≤ C/n := by
  sorry

end I2Moments
