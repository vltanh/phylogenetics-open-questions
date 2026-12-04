module
public import I2Moments.Main
public noncomputable section

namespace I2MomentsChallenge
open I2Moments Filter Topology
open scoped BigOperators

theorem finiteMean (M : Model) (n : ℕ) (hn : 3≤n) : mean M n = cladeSum M n (rootMean M) / (n-2 : ℕ) :=
  I2Moments.finiteMean M n hn

theorem finiteVariance (M : Model) (n : ℕ) (hn : 3≤n) : variance M n = cladeSum M n (rootVariance M) / ((n-2 : ℕ) : ℝ)^2 :=
  I2Moments.finiteVariance M n hn

theorem small (M : Model) (n : ℕ) (hn : 1≤n ∧ n≤2) : mean M n=0 ∧ variance M n=0 :=
  I2Moments.small M n hn

theorem fourLeafBound (n : ℕ) (hn : 4≤n) : (4/45 : ℝ)*n ≤ ((n-2 : ℕ) : ℝ)^2 * variance .yule n ∧ (1/20 : ℝ)*n ≤ ((n-2 : ℕ) : ℝ)^2 * variance .uniform n :=
  I2Moments.fourLeafBound n hn

theorem yuleRootMean (k : ℕ) (hk : 3≤k) : rootMean .yule k = ((k/2 : ℕ) : ℝ)/(2*(k/2)-1 : ℕ) :=
  I2Moments.yuleRootMean k hk

theorem differentCenters : alpha .yule < 1/2 ∧ (97/192 : ℝ) ≤ alpha .uniform :=
  I2Moments.differentCenters

theorem yuleMeanFour : mean .yule 4 = 2/3 :=
  I2Moments.yuleMeanFour

theorem uncond_hasSum : HasSum uncond 1 :=
  I2Moments.uncond_hasSum

theorem error_le_variance (M : Model) (n : ℕ) (gap : ℝ) (hg : 0 < gap)
    (hgap : thresholdGap M n gap) :
    error M n ≤ variance M n / gap^2 :=
  I2Moments.error_le_variance M n gap hg hgap

theorem limitingVarianceLower (M : Model) (v : ℝ)
    (hv : Tendsto (fun n : ℕ => (n : ℝ) * variance M n) atTop (𝓝 v)) :
    limitVarianceFloor M ≤ v :=
  I2Moments.limitingVarianceLower M v hv

theorem thresholdError_of_limits (M : Model) (v : ℝ)
    (hm : Tendsto (mean M) atTop (𝓝 (alpha M)))
    (hv : Tendsto (fun n : ℕ => (n : ℝ) * variance M n) atTop (𝓝 v)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, error M n ≤ C/n :=
  I2Moments.thresholdError_of_limits M v hm hv

end I2MomentsChallenge
