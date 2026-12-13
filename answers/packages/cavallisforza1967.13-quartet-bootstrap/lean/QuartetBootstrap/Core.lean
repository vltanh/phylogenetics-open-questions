import Mathlib

open scoped BigOperators

namespace QuartetBootstrap

open Classical

abbrev Taxon := Fin 4
abbrev PairIndex := Fin 6
abbrev Split := Fin 3
abbrev Distances := PairIndex → ℝ

def first : PairIndex → Taxon := ![0, 0, 0, 1, 1, 2]
def second : PairIndex → Taxon := ![1, 2, 3, 2, 3, 3]

def partner (s : Split) : Taxon → Taxon :=
  ![![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] s

noncomputable def pairDistance (d : Distances) (i j : Taxon) : ℝ :=
  ∑ r : PairIndex,
    if (first r = i ∧ second r = j) ∨ (first r = j ∧ second r = i) then d r else 0

noncomputable def opposite (d : Distances) (s : Split) : ℝ :=
  (![d 0 + d 5, d 1 + d 4, d 2 + d 3] : Split → ℝ) s

noncomputable def signedCentral (d : Distances) (s : Split) : ℝ :=
  ((∑ t : Split, opposite d t) - 3 * opposite d s) / 4

noncomputable def rowTotal (d : Distances) (i : Taxon) : ℝ :=
  ∑ j : Taxon, pairDistance d i j

noncomputable def pendant (d : Distances) (s : Split) (i : Taxon) : ℝ :=
  let j := partner s i
  (2 * pairDistance d i j + rowTotal d i - rowTotal d j) / 4

noncomputable def residual (d : Distances) (s : Split)
    (w : Taxon → ℝ) (z : ℝ) : ℝ :=
  ∑ r : PairIndex,
    (d r - (w (first r) + w (second r) +
        (if partner s (first r) = second r then 0 else z))) ^ 2

def IsSmallest (d : Distances) (s : Split) : Prop :=
  ∀ t : Split, opposite d s ≤ opposite d t

def HasTriangleInequalities (d : Distances) : Prop :=
  ∀ i j k : Taxon, pairDistance d i k ≤ pairDistance d i j + pairDistance d j k

def NonnegativeFit (w : Taxon → ℝ) (z : ℝ) : Prop :=
  0 ≤ z ∧ ∀ i, 0 ≤ w i

/-- Theorem 1, unrestricted least squares on a fixed labelled split. -/
theorem signed_fit (d : Distances) (s t u : Split)
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    (∀ (w : Taxon → ℝ) (z : ℝ),
      residual d s (pendant d s) (signedCentral d s) ≤ residual d s w z) ∧
    residual d s (pendant d s) (signedCentral d s) = (opposite d t - opposite d u) ^ 2 / 4 := by
  sorry

/-- Theorem 1, constrained optimality from a feasible smallest-sum split. -/
theorem nonnegative_fit (d : Distances) (s : Split) (hs : IsSmallest d s)
    (hpendant : ∀ i, 0 ≤ pendant d s i) :
    NonnegativeFit (pendant d s) (signedCentral d s) ∧
    ∀ (t : Split) (w : Taxon → ℝ) (z : ℝ), NonnegativeFit w z →
      residual d s (pendant d s) (signedCentral d s) ≤ residual d t w z := by
  sorry

/-- Theorem 1, all optimal splits on triangle-inequality data, including ties. -/
theorem metric_optimal_splits (d : Distances) (hmetric : HasTriangleInequalities d)
    (s : Split) :
    IsSmallest d s ↔
      ∃ (w : Taxon → ℝ) (z : ℝ), NonnegativeFit w z ∧
        ∀ (t : Split) (w' : Taxon → ℝ) (z' : ℝ), NonnegativeFit w' z' →
          residual d s w z ≤ residual d t w' z' := by
  sorry

structure WeightedLaw (Ω : Type) [Fintype Ω] where
  mass : Ω → ℝ
  nonnegative : ∀ x, 0 ≤ mass x
  normalized : (∑ x : Ω, mass x) = 1

noncomputable def mean {Ω : Type} [Fintype Ω] (law : WeightedLaw Ω) (f : Ω → ℝ) : ℝ :=
  ∑ x : Ω, law.mass x * f x

noncomputable def variance {Ω : Type} [Fintype Ω]
    (law : WeightedLaw Ω) (f : Ω → ℝ) : ℝ :=
  mean law (fun x => (f x - mean law f)^2)

noncomputable def extension {Ω : Type}
    (select : Ω → Option Split) (lengths : Ω → ℝ) (s : Split) (x : Ω) : ℝ :=
  if select x = some s then lengths x else 0

noncomputable def splitProbability {Ω : Type} [Fintype Ω]
    (law : WeightedLaw Ω) (select : Ω → Option Split) (s : Split) : ℝ :=
  mean law (extension select (fun _ => 1) s)

/-- Proposition 2, finite unconditional variance of the zero-extended coordinate. -/
theorem split_variance {Ω : Type} [Fintype Ω] (law : WeightedLaw Ω)
    (select : Ω → Option Split) (lengths : Ω → ℝ) (s : Split)
    (hp : 0 < splitProbability law select s) :
    let p := splitProbability law select s
    let mu := mean law (extension select lengths s) / p
    let v := mean law (extension select (fun x => (lengths x - mu)^2) s) / p
    variance law (extension select lengths s) = p * v + p * (1 - p) * mu^2 := by
  sorry

/-- Proposition 2, covariance for distinct mutually exclusive split coordinates. -/
theorem split_covariance {Ω : Type} [Fintype Ω] (law : WeightedLaw Ω)
    (select : Ω → Option Split) (lengths : Ω → ℝ) (s t : Split) (hst : s ≠ t) :
    let a := extension select lengths s
    let b := extension select lengths t
    mean law (fun x => (a x - mean law a) * (b x - mean law b)) =
      -(mean law a * mean law b) := by
  sorry

abbrev Counts := Fin 5 → Fin 6

def countVectors : Finset Counts :=
  Finset.univ.filter (fun c => (∑ i : Fin 5, (c i).val) = 5)

def multiplicity (c : Counts) : ℕ :=
  (Nat.factorial 5) / (∏ i : Fin 5, Nat.factorial (c i).val)

def tableChords : PairIndex → Fin 5 → ℕ :=
  ![![2568, 6886, 2211, 4957, 0],
    ![1816, 4611, 2828, 2159, 0],
    ![1868, 1457, 3021, 2858, 1131],
    ![1092, 4787, 1549, 2896, 0],
    ![2258, 6132, 1023, 6871, 1131],
    ![2167, 4374, 2280, 4921, 1131]]

def chord (corrected : Bool) (r : PairIndex) (i : Fin 5) : ℕ :=
  if corrected = true ∧ r = 4 ∧ i = 3 then 7463 else tableChords r i

noncomputable def resampled (corrected : Bool) (c : Counts) (r : PairIndex) : ℝ :=
  Real.sqrt (↑(∑ i : Fin 5, (c i).val * (chord corrected r i)^2) : ℝ) / 10000

noncomputable def selectMin (f : Split → ℝ) : Split :=
  if f 0 ≤ f 1 ∧ f 0 ≤ f 2 then 0 else if f 1 ≤ f 2 then 1 else 2

noncomputable def chosen (d : Distances) : Option Split :=
  if opposite d 0 = opposite d 1 ∧ opposite d 1 = opposite d 2 then none
  else some (selectMin (opposite d))

noncomputable def rawBest (d : Distances) : Split :=
  selectMin (![|opposite d 1 - opposite d 2|,
    |opposite d 0 - opposite d 2|, |opposite d 0 - opposite d 1|] : Split → ℝ)

noncomputable def splitWeight (corrected : Bool) (s : Option Split) : ℕ :=
  ∑ c ∈ countVectors, if chosen (resampled corrected c) = s then multiplicity c else 0

/-- Proposition 3, exact exhaustive mass counts for both table versions. -/
theorem historical_counts (corrected : Bool) :
    countVectors.card = 126 ∧
    (∑ c ∈ countVectors, multiplicity c) = 3125 ∧
    (∀ c ∈ countVectors, ∀ i,
      0 ≤ pendant (resampled corrected c)
        (selectMin (opposite (resampled corrected c))) i) ∧
    splitWeight corrected (some 0) = 0 ∧ splitWeight corrected (some 1) = 56 ∧
    splitWeight corrected (some 2) = 3068 ∧ splitWeight corrected none = 1 := by
  sorry

noncomputable def inadmissibleRaw (corrected : Bool) : Finset Counts :=
  countVectors.filter (fun c => ∃ s : Split,
    chosen (resampled corrected c) = some s ∧ rawBest (resampled corrected c) ≠ s)

/-- Proposition 3, differences with unrestricted residual selection. -/
theorem historical_unrestricted (corrected : Bool) :
    (inadmissibleRaw corrected).card = 7 ∧
    (∑ c ∈ inadmissibleRaw corrected, multiplicity c) = 125 ∧
    ∀ c ∈ inadmissibleRaw corrected,
      signedCentral (resampled corrected c) (rawBest (resampled corrected c)) < 0 := by
  sorry


noncomputable def empiricalMean (g : Counts → ℝ) : ℝ :=
  (∑ c ∈ countVectors, (multiplicity c : ℝ) * g c) / 3125

noncomputable def selectedCentral (corrected : Bool) (s : Split) (c : Counts) : ℝ :=
  let d := resampled corrected c
  if chosen d = some s then signedCentral d s else 0

noncomputable def fullCentralSD (corrected : Bool) (s : Split) : ℝ :=
  let f := selectedCentral corrected s
  let mu := empiricalMean f
  Real.sqrt (empiricalMean (fun c => (f c - mu)^2))

noncomputable def conditionalCentralSD (corrected : Bool) (s : Split) : ℝ :=
  let p := (splitWeight corrected (some s) : ℝ) / 3125
  let mu := empiricalMean (selectedCentral corrected s) / p
  Real.sqrt ((empiricalMean fun c =>
    let d := resampled corrected c
    if chosen d = some s then (signedCentral d s - mu)^2 else 0) / p)

noncomputable def fittedPendant (corrected : Bool) (i : Taxon) (c : Counts) : ℝ :=
  let d := resampled corrected c
  pendant d (selectMin (opposite d)) i

noncomputable def pendantSD (corrected : Bool) (i : Taxon) : ℝ :=
  let p := fittedPendant corrected i
  let mu := empiricalMean p
  Real.sqrt (empiricalMean fun c => (p c - mu)^2)

/-- Proposition 3 and Table 1, numeric outcomes to five decimal places. -/
theorem historical_sd_bounds :
    |fullCentralSD true 2 - 0.10103| < 0.000005 ∧
    |conditionalCentralSD true 2 - 0.09515| < 0.000005 ∧
    |pendantSD true 0 - 0.06750| < 0.000005 ∧
    |pendantSD true 1 - 0.13983| < 0.000005 ∧
    |pendantSD true 2 - 0.06096| < 0.000005 ∧
    |pendantSD true 3 - 0.09548| < 0.000005 ∧
    |fullCentralSD false 2 - 0.09772| < 0.000005 := by
  sorry

end QuartetBootstrap
