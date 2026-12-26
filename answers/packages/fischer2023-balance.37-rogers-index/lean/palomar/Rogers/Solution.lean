module
public import Rogers.Results
public noncomputable section

namespace RogersChallenge
open Rogers Filter Topology
open scoped BigOperators

theorem finiteMean (M : Model) (n : ℕ) (hn : 1≤n) : mean M n = ((n-1 : ℕ) : ℝ)-g M n :=
  Rogers.finiteMean M n hn

theorem finiteVariance (M : Model) (n : ℕ) (hn : 1≤n) : variance M n = h M n + g M n - (g M n)^2 :=
  Rogers.finiteVariance M n hn

theorem stairsMoments (M : Model) (n : ℕ) (hn : 1≤n) : stairsMean M n = mean M n / (n-1 : ℕ) ∧ stairsVar M n = variance M n / ((n-1 : ℕ) : ℝ)^2 :=
  Rogers.stairsMoments M n hn

theorem finiteLowerBound (n : ℕ) (hn : 4≤n) : (4/45 : ℝ)*n ≤ variance .yule n ∧ (1/20 : ℝ)*n ≤ variance .uniform n :=
  Rogers.finiteLowerBound n hn

theorem centerOrder : alpha .yule < 2/3 ∧ (2/3 : ℝ) < alpha .uniform :=
  Rogers.centerOrder

theorem balancedCoefficients (M : Model) (n : ℕ) (hn : 1 ≤ n) :
    balancedFirst M n = g M n ∧ balancedSecond M n = h M n :=
  Rogers.balancedCoefficients M n hn

theorem j_add_balanced (t : Tree) : t.j + t.balanced = t.size - 1 :=
  Rogers.j_add_balanced t

theorem finiteMeanClades (M : Model) (n : ℕ) (hn : 1≤n) :
    mean M n = cladeSum M n (additiveRootMean M rogersToll) :=
  Rogers.finiteMeanClades M n hn

theorem finiteVarianceClades (M : Model) (n : ℕ) (hn : 1≤n) :
    variance M n = cladeSum M n (additiveRootVariance M rogersToll) :=
  Rogers.finiteVarianceClades M n hn

theorem error_le_variance (M : Model) (n : ℕ) (gap : ℝ) (hg : 0 < gap)
    (hgap : thresholdGap M n gap) :
    error M n ≤ stairsVar M n / gap^2 :=
  Rogers.error_le_variance M n gap hg hgap

theorem scaledLimits (M : Model) (v : ℝ)
    (hm : Tendsto (fun n : ℕ => (mean M n - n*alpha M)/Real.sqrt n) atTop (𝓝 0))
    (hv : Tendsto (fun n : ℕ => variance M n / n) atTop (𝓝 v)) :
    Tendsto (stairsMean M) atTop (𝓝 (alpha M)) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * stairsVar M n) atTop (𝓝 v) :=
  Rogers.scaledLimits M v hm hv

theorem limitingVarianceLower (M : Model) (v : ℝ)
    (hv : Tendsto (fun n : ℕ => variance M n / n) atTop (𝓝 v)) :
    limitVarianceFloor M ≤ v :=
  Rogers.limitingVarianceLower M v hv

theorem risk_of_limits (M : Model) (v : ℝ)
    (hm : Tendsto (fun n : ℕ => (mean M n - n*alpha M)/Real.sqrt n) atTop (𝓝 0))
    (hv : Tendsto (fun n : ℕ => variance M n / n) atTop (𝓝 v)) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, error M n ≤ C/n :=
  Rogers.risk_of_limits M v hm hv

end RogersChallenge
