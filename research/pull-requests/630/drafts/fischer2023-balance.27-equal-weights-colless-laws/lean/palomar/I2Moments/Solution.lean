module
public import I2Moments.Main
public noncomputable section
namespace I2MomentsChallenge
open I2Moments Filter Topology
open scoped BigOperators

theorem finiteMean (M : Model) (n : ℕ) (hn : 3≤n) : mean M n = cladeSum M n (rootMean M) / (n-2 : ℕ) := by
  apply I2Moments.finiteMean <;> assumption

theorem finiteVariance (M : Model) (n : ℕ) (hn : 3≤n) : variance M n = cladeSum M n (rootVariance M) / ((n-2 : ℕ) : ℝ)^2 := by
  apply I2Moments.finiteVariance <;> assumption

theorem small (M : Model) (n : ℕ) (hn : 1≤n ∧ n≤2) : mean M n=0 ∧ variance M n=0 := by
  apply I2Moments.small <;> assumption

theorem fourLeafBound (n : ℕ) (hn : 4≤n) : (4/45 : ℝ)*n ≤ ((n-2 : ℕ) : ℝ)^2 * variance .yule n ∧ (1/20 : ℝ)*n ≤ ((n-2 : ℕ) : ℝ)^2 * variance .uniform n := by
  apply I2Moments.fourLeafBound <;> assumption

theorem yuleRootMean (k : ℕ) (hk : 3≤k) : rootMean .yule k = ((k/2 : ℕ) : ℝ)/(2*(k/2)-1 : ℕ) := by
  apply I2Moments.yuleRootMean <;> assumption

theorem limitingMean (M : Model) : Tendsto (fun n : ℕ => Real.sqrt n*(mean M n-alpha M)) atTop (𝓝 0) := by
  apply I2Moments.limitingMean <;> assumption

theorem limitingLaw (M : Model) : ∃ v : ℝ, (match M with | .yule => (4/45 : ℝ) | .uniform => 1/20) ≤ v ∧ (M = .yule → v=yuleSigmaSq) ∧ Tendsto (fun n : ℕ => (n : ℝ)*variance M n) atTop (𝓝 v) ∧ ∀ x : ℝ, Tendsto (fun n => scaledCDF M n x) atTop (𝓝 (normalCDF (x/Real.sqrt v))) := by
  apply I2Moments.limitingLaw <;> assumption

theorem differentCenters : alpha .yule < 1/2 ∧ (97/192 : ℝ) ≤ alpha .uniform := by
  apply I2Moments.differentCenters <;> assumption

theorem thresholdError (M : Model) : ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, error M n ≤ C/n := by
  apply I2Moments.thresholdError <;> assumption
end I2MomentsChallenge
