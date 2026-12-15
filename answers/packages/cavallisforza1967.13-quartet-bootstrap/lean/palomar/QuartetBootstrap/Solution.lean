module
public import QuartetBootstrap.Core
public section

namespace QuartetBootstrapChallenge
open QuartetBootstrap Finset
open scoped Classical

theorem signed_fit (d : Distances) (s t u : Split)
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    (∀ (w : Taxon → ℝ) (z : ℝ),
      residual d s (pendant d s) (signedCentral d s) ≤ residual d s w z) ∧
    residual d s (pendant d s) (signedCentral d s) = (opposite d t - opposite d u) ^ 2 / 4 :=
  QuartetBootstrap.signed_fit d s t u hst hsu htu

theorem unique_signed_fit (d : Distances) (s : Split) (w : Taxon → ℝ) (z : ℝ)
    (h : residual d s w z ≤ residual d s (pendant d s) (signedCentral d s)) :
    w = pendant d s ∧ z = signedCentral d s :=
  QuartetBootstrap.unique_signed_fit d s w z h

theorem nonnegative_fit (d : Distances) (s : Split) (hs : IsSmallest d s)
    (hpendant : ∀ i, 0 ≤ pendant d s i) :
    NonnegativeFit (pendant d s) (signedCentral d s) ∧
    ∀ (t : Split) (w : Taxon → ℝ) (z : ℝ), NonnegativeFit w z →
      residual d s (pendant d s) (signedCentral d s) ≤ residual d t w z :=
  QuartetBootstrap.nonnegative_fit d s hs hpendant

theorem unique_optimal_fit (d : Distances) (s : Split) (hs : IsSmallest d s)
    (t : Split) (w : Taxon → ℝ) (z : ℝ) (hz : 0 ≤ z)
    (h : residual d t w z ≤ residual d s (pendant d s) (signedCentral d s)) :
    IsSmallest d t ∧ w = pendant d s ∧ z = signedCentral d s :=
  QuartetBootstrap.unique_optimal_fit d s hs t w z hz h

theorem metric_optimal_splits (d : Distances) (hmetric : HasTriangleInequalities d)
    (s : Split) :
    IsSmallest d s ↔
      ∃ (w : Taxon → ℝ) (z : ℝ), NonnegativeFit w z ∧
        ∀ (t : Split) (w' : Taxon → ℝ) (z' : ℝ), NonnegativeFit w' z' →
          residual d s w z ≤ residual d t w' z' :=
  QuartetBootstrap.metric_optimal_splits d hmetric s

theorem split_variance {Ω : Type} [Fintype Ω] (law : WeightedLaw Ω)
    (select : Ω → Option Split) (lengths : Ω → ℝ) (s : Split)
    (hp : 0 < splitProbability law select s) :
    let p := splitProbability law select s
    let mu := mean law (extension select lengths s) / p
    let v := mean law (extension select (fun x => (lengths x - mu)^2) s) / p
    variance law (extension select lengths s) = p * v + p * (1 - p) * mu^2 :=
  QuartetBootstrap.split_variance law select lengths s hp

theorem split_covariance {Ω : Type} [Fintype Ω] (law : WeightedLaw Ω)
    (select : Ω → Option Split) (lengths : Ω → ℝ) (s t : Split) (hst : s ≠ t) :
    let a := extension select lengths s
    let b := extension select lengths t
    mean law (fun x => (a x - mean law a) * (b x - mean law b)) =
      -(mean law a * mean law b) :=
  QuartetBootstrap.split_covariance law select lengths s t hst

theorem topology_covariance {Ω T I : Type} [Fintype Ω] [Fintype T] [DecidableEq T]
    (law : WeightedLaw Ω) (topology : Ω → T) (coordinates : Ω → I → Option ℝ) (i j : I) :
    let y := fun (k : I) (x : Ω) => (coordinates x k).getD 0
    let S := fun (t : T) => Finset.univ.filter (fun x => topology x = t)
    let p := fun (t : T) => ∑ x ∈ S t, law.mass x
    let mu := fun (t : T) (k : I) =>
      if 0 < p t then (∑ x ∈ S t, law.mass x * y k x) / p t else 0
    mean law (fun x => (y i x - mean law (y i)) * (y j x - mean law (y j))) =
      ∑ t : T, ((∑ x ∈ S t, law.mass x * ((y i x - mu t i) * (y j x - mu t j))) +
        p t * ((mu t i - mean law (y i)) * (mu t j - mean law (y j)))) :=
  QuartetBootstrap.topology_covariance law topology coordinates i j

theorem historical_counts (corrected : Bool) :
    countVectors.card = 126 ∧
    (∑ c ∈ countVectors, QuartetBootstrap.multiplicity c) = 3125 ∧
    (∀ c ∈ countVectors, ∀ i,
      0 ≤ pendant (resampled corrected c)
        (selectMin (opposite (resampled corrected c))) i) ∧
    splitWeight corrected (some 0) = 0 ∧ splitWeight corrected (some 1) = 56 ∧
    splitWeight corrected (some 2) = 3068 ∧ splitWeight corrected none = 1 :=
  QuartetBootstrap.historical_counts corrected

theorem historical_unrestricted (corrected : Bool) :
    (inadmissibleRaw corrected).card = 7 ∧
    (∑ c ∈ inadmissibleRaw corrected, QuartetBootstrap.multiplicity c) = 125 ∧
    ∀ c ∈ inadmissibleRaw corrected,
      signedCentral (resampled corrected c) (rawBest (resampled corrected c)) < 0 :=
  QuartetBootstrap.historical_unrestricted corrected

theorem historical_sd_bounds :
    |fullCentralSD true 2 - 0.10103| < 0.000005 ∧
    |conditionalCentralSD true 2 - 0.09515| < 0.000005 ∧
    |pendantSD true 0 - 0.06750| < 0.000005 ∧
    |pendantSD true 1 - 0.13983| < 0.000005 ∧
    |pendantSD true 2 - 0.06096| < 0.000005 ∧
    |pendantSD true 3 - 0.09548| < 0.000005 ∧
    |fullCentralSD false 2 - 0.09772| < 0.000005 :=
  QuartetBootstrap.historical_sd_bounds

theorem rooted_design_injective {E I : Type} [Fintype I]
    (B : E → I → ℝ) (rank : I → ℕ)
    (hpath : ∀ i : I, ∃ e : E,
      (∀ x : I → ℝ, (∑ j, B e j * x j) = x i) ∨
      ∃ k : I, rank k < rank i ∧ ∀ x : I → ℝ, (∑ j, B e j * x j) = x i - x k) :
    Function.Injective (fun x : I → ℝ => fun e => ∑ i, B e i * x i) :=
  QuartetBootstrap.rooted_design_injective B rank hpath

theorem rooted_normal_equations {E I : Type} [Fintype E] [Fintype I]
    (B : E → I → ℝ) (y w : E → ℝ) (hw : ∀ e, 0 < w e)
    (hB : Function.Injective (fun x : I → ℝ => fun e => ∑ i, B e i * x i)) :
    let A := fun (x : I → ℝ) (e : E) => ∑ i, B e i * x i
    let loss := fun (x : I → ℝ) => ∑ e, w e * (A x e - y e)^2
    let normal := fun (x : I → ℝ) => ∀ i, (∑ e, B e i * w e * (A x e - y e)) = 0
    ∃ x : I → ℝ, (∀ z, normal z ↔ z = x) ∧ (∀ z, z ≠ x → loss x < loss z) :=
  QuartetBootstrap.rooted_normal_equations B y w hw hB

theorem first_accept {X : Type} (step : X → Option X) (stop : X → X → Bool)
    (n : ℕ) (x z : X) :
    iterateFit step stop n x = some z ↔ Accepted step stop n x z :=
  QuartetBootstrap.first_accept step stop n x z

theorem choice {X : Type} (score : X → ℝ) (xs : List X) :
    (chooseFit score xs = none ∧ xs = []) ∨
      ∃ p x q, xs = p ++ x :: q ∧ chooseFit score xs = some x ∧
      (∀ y ∈ p, score y < score x) ∧ (∀ y ∈ q, score y ≤ score x) :=
  QuartetBootstrap.choice score xs

theorem successful_law {Ω : Type} [Fintype Ω] (law : WeightedLaw Ω)
    (valid : Ω → Prop) [DecidablePred valid]
    (pos : 0 < ∑ s, if valid s then law.mass s else 0) :
    ∃ u : WeightedLaw Ω, ∀ s,
      u.mass s = (if valid s then law.mass s else 0) /
        (∑ j, if valid j then law.mass j else 0) :=
  QuartetBootstrap.successful_law law valid pos

theorem optional_dimension {Ω : Type} [Fintype Ω] (law : WeightedLaw Ω)
    (x : Ω → Option ℝ) (hp : 0 < mean law (fun s => if (x s).isSome then 1 else 0)) :
    let p := mean law (fun s => if (x s).isSome then 1 else 0)
    let y := fun s => (x s).getD 0
    let m := mean law y / p
    let v := mean law (fun s => if (x s).isSome then (y s - m)^2 else 0) / p
    variance law y = p * v + p * (1-p) * m^2 :=
  QuartetBootstrap.optional_dimension law x hp

theorem rounding_bound (cost ratio : ℝ) (lo : lowerCost ≤ cost)
    (pos : 0 ≤ ratio) (hi : ratio ≤ upperProduct) :
    ratio * Real.sqrt ratio / Real.exp cost < 7/2 :=
  QuartetBootstrap.rounding_bound cost ratio lo pos hi

end QuartetBootstrapChallenge
