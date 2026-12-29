import QuartetBootstrap.Core

open scoped BigOperators
open QuartetBootstrap

namespace QuartetBootstrapChallenge

theorem signed_fit (d : Distances) (s t u : Split)
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    (∀ (w : Taxon → ℝ) (z : ℝ),
      residual d s (pendant d s) (signedCentral d s) ≤ residual d s w z) ∧
    residual d s (pendant d s) (signedCentral d s) = (opposite d t - opposite d u) ^ 2 / 4 := by
  exact QuartetBootstrap.signed_fit d s t u hst hsu htu

theorem nonnegative_fit (d : Distances) (s : Split) (hs : IsSmallest d s)
    (hpendant : ∀ i, 0 ≤ pendant d s i) :
    NonnegativeFit (pendant d s) (signedCentral d s) ∧
    ∀ (t : Split) (w : Taxon → ℝ) (z : ℝ), NonnegativeFit w z →
      residual d s (pendant d s) (signedCentral d s) ≤ residual d t w z := by
  exact QuartetBootstrap.nonnegative_fit d s hs hpendant

theorem metric_optimal_splits (d : Distances) (hmetric : HasTriangleInequalities d)
    (s : Split) :
    IsSmallest d s ↔
      ∃ (w : Taxon → ℝ) (z : ℝ), NonnegativeFit w z ∧
        ∀ (t : Split) (w' : Taxon → ℝ) (z' : ℝ), NonnegativeFit w' z' →
          residual d s w z ≤ residual d t w' z' := by
  exact QuartetBootstrap.metric_optimal_splits d hmetric s

theorem split_variance {Ω : Type} [Fintype Ω] (law : WeightedLaw Ω)
    (select : Ω → Option Split) (lengths : Ω → ℝ) (s : Split)
    (hp : 0 < splitProbability law select s) :
    let p := splitProbability law select s
    let mu := mean law (extension select lengths s) / p
    let v := mean law (extension select (fun x => (lengths x - mu)^2) s) / p
    variance law (extension select lengths s) = p * v + p * (1 - p) * mu^2 := by
  exact QuartetBootstrap.split_variance law select lengths s hp

theorem split_covariance {Ω : Type} [Fintype Ω] (law : WeightedLaw Ω)
    (select : Ω → Option Split) (lengths : Ω → ℝ) (s t : Split) (hst : s ≠ t) :
    let a := extension select lengths s
    let b := extension select lengths t
    mean law (fun x => (a x - mean law a) * (b x - mean law b)) =
      -(mean law a * mean law b) := by
  exact QuartetBootstrap.split_covariance law select lengths s t hst

theorem historical_counts (corrected : Bool) :
    countVectors.card = 126 ∧
    (∑ c ∈ countVectors, QuartetBootstrap.multiplicity c) = 3125 ∧
    (∀ c ∈ countVectors, ∀ i,
      0 ≤ pendant (resampled corrected c)
        (selectMin (opposite (resampled corrected c))) i) ∧
    splitWeight corrected (some 0) = 0 ∧ splitWeight corrected (some 1) = 56 ∧
    splitWeight corrected (some 2) = 3068 ∧ splitWeight corrected none = 1 := by
  exact QuartetBootstrap.historical_counts corrected

theorem historical_unrestricted (corrected : Bool) :
    (inadmissibleRaw corrected).card = 7 ∧
    (∑ c ∈ inadmissibleRaw corrected, QuartetBootstrap.multiplicity c) = 125 ∧
    ∀ c ∈ inadmissibleRaw corrected,
      signedCentral (resampled corrected c) (rawBest (resampled corrected c)) < 0 := by
  exact QuartetBootstrap.historical_unrestricted corrected

theorem historical_sd_bounds :
    |fullCentralSD true 2 - 0.10103| < 0.000005 ∧
    |conditionalCentralSD true 2 - 0.09515| < 0.000005 ∧
    |pendantSD true 0 - 0.06750| < 0.000005 ∧
    |pendantSD true 1 - 0.13983| < 0.000005 ∧
    |pendantSD true 2 - 0.06096| < 0.000005 ∧
    |pendantSD true 3 - 0.09548| < 0.000005 ∧
    |fullCentralSD false 2 - 0.09772| < 0.000005 := by
  exact QuartetBootstrap.historical_sd_bounds

end QuartetBootstrapChallenge
