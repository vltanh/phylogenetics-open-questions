module
public import Mathlib

@[expose] public noncomputable section

namespace QuartetBootstrap

open scoped Classical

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

noncomputable def inadmissibleRaw (corrected : Bool) : Finset Counts :=
  countVectors.filter (fun c => ∃ s : Split,
    chosen (resampled corrected c) = some s ∧ rawBest (resampled corrected c) ≠ s)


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

end QuartetBootstrap
