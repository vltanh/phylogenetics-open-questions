module
public import Rogers.Main
public noncomputable section
namespace RogersChallenge
open Rogers Filter Topology
open scoped BigOperators

theorem finiteMean (M : Model) (n : ℕ) (hn : 1≤n) : mean M n = ((n-1 : ℕ) : ℝ)-g M n := by
  apply Rogers.finiteMean <;> assumption

theorem finiteVariance (M : Model) (n : ℕ) (hn : 1≤n) : variance M n = h M n + g M n - (g M n)^2 := by
  apply Rogers.finiteVariance <;> assumption

theorem stairsMoments (M : Model) (n : ℕ) (hn : 1≤n) : stairsMean M n = mean M n / (n-1 : ℕ) ∧ stairsVar M n = variance M n / ((n-1 : ℕ) : ℝ)^2 := by
  apply Rogers.stairsMoments <;> assumption

theorem finiteLowerBound (n : ℕ) (hn : 4≤n) : (4/45 : ℝ)*n ≤ variance .yule n ∧ (1/20 : ℝ)*n ≤ variance .uniform n := by
  apply Rogers.finiteLowerBound <;> assumption

theorem asymptoticMean (M : Model) : Tendsto (fun n : ℕ => (mean M n - n*alpha M)/Real.sqrt n) atTop (𝓝 0) := by
  apply Rogers.asymptoticMean <;> assumption

theorem gaussian (M : Model) : ∃ v : ℝ, (match M with | .yule => (4/45 : ℝ) | .uniform => 1/20) ≤ v ∧ Tendsto (fun n : ℕ => variance M n / n) atTop (𝓝 v) ∧ ∀ x : ℝ, Tendsto (fun n => dist M n x) atTop (𝓝 (normalCDF (x/Real.sqrt v))) := by
  apply Rogers.gaussian <;> assumption

theorem centerOrder : alpha .yule < 2/3 ∧ (2/3 : ℝ) < alpha .uniform := by
  apply Rogers.centerOrder <;> assumption

theorem risk (M : Model) : ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, error M n ≤ C/n := by
  apply Rogers.risk <;> assumption
end RogersChallenge
