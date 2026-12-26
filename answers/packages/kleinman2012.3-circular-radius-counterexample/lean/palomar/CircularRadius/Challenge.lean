-- BEGIN SHARED DEFINITIONS
module

public import Mathlib

@[expose] public section

set_option autoImplicit false
open scoped BigOperators

noncomputable section

namespace CircularRadius

/-! Generic linear criteria. No geometric fact or radius claim is assumed in
these definitions. The data and errors are unrestricted real coordinate arrays. -/

def l1 {P : Type*} [Fintype P] (a : P → ℝ) : ℝ := ∑ p, |a p|

def signal {P S : Type*} [Fintype P] (edges : Finset S)
    (b : S → P → ℝ) (a : P → ℝ) : ℝ :=
  ∑ s ∈ edges, ∑ p, a p * b s p

def PairHasRadius {P S : Type*} [Fintype P]
    (edges : Finset S) (b : S → P → ℝ) (a : P → ℝ) (r : ℝ) : Prop :=
  ∀ (w : S → ℝ) (m ε : ℝ) (d : P → ℝ), 0 < m →
    (∀ s ∈ edges, m ≤ w s) → 0 ≤ ε → ε < r * m →
    (∀ p, |d p - ∑ s ∈ edges, w s * b s p| ≤ ε) →
    0 < ∑ p, a p * d p

def LinearHasRadius {I P S : Type*} [Fintype P]
    (edges : I → Finset S) (b : S → P → ℝ) (a : I → P → ℝ)
    (r : ℝ) : Prop :=
  ∀ (i : I) (w : S → ℝ) (m ε : ℝ) (d : P → ℝ), 0 < m →
    (∀ s ∈ edges i, m ≤ w s) → 0 ≤ ε → ε < r * m →
    (∀ p, |d p - ∑ s ∈ edges i, w s * b s p| ≤ ε) →
    ∀ j : I, j ≠ i → (∑ p, a i p * d p) < ∑ p, a j p * d p

def noiseDirection (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

/-! Actual five-taxon systems, as an orbit under all relabellings. -/

abbrev Taxon := Fin 5
abbrev Coord := Taxon × Taxon
abbrev SystemId := Fin 30
abbrev Tour := Finset Coord
abbrev Coefficients := SystemId → Coord → ℤ

def splitUniverse : Finset ℕ := (Finset.range 16).erase 0
def trivialSplits : Finset ℕ := {1, 2, 4, 8, 15}
def baseSystem : Finset ℕ := trivialSplits ∪ {3, 7, 12}

def normalizeMask (s : ℕ) : ℕ := min s (31 - s)

def relabelMask (π : Equiv.Perm Taxon) (s : ℕ) : ℕ :=
  normalizeMask (∑ i : Taxon, if s.testBit i.val then 2 ^ (π i).val else 0)

def relabelSystem (π : Equiv.Perm Taxon) (s : Finset ℕ) : Finset ℕ :=
  s.image (relabelMask π)

def orbit : Finset (Finset ℕ) :=
  (Finset.univ : Finset (Equiv.Perm Taxon)).image (fun π => relabelSystem π baseSystem)

def nontrivialSystem : SystemId → Finset ℕ :=
  ![{3, 5, 7}, {3, 6, 7}, {3, 7, 11}, {3, 7, 12}, {3, 9, 11},
    {3, 10, 11}, {3, 11, 12}, {3, 12, 13}, {3, 12, 14}, {5, 6, 7},
    {5, 7, 10}, {5, 7, 13}, {5, 9, 13}, {5, 10, 11}, {5, 10, 13},
    {5, 10, 14}, {5, 12, 13}, {6, 7, 9}, {6, 7, 14}, {6, 9, 11},
    {6, 9, 13}, {6, 9, 14}, {6, 10, 14}, {6, 12, 14}, {9, 10, 11},
    {9, 11, 13}, {9, 12, 13}, {10, 11, 14}, {10, 12, 14}, {12, 13, 14}]

def system (i : SystemId) : Finset ℕ := trivialSplits ∪ nontrivialSystem i

def cut (s : ℕ) (p : Coord) : ℤ :=
  if s.testBit p.1.val = s.testBit p.2.val then 0 else 1

def nextTaxon (i : Taxon) : Taxon := ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩

def tourOfPermutation (π : Equiv.Perm Taxon) : Tour :=
  let forward := (Finset.univ : Finset Taxon).image (fun i => (π i, π (nextTaxon i)))
  forward ∪ forward.image Prod.swap

def allTours : Finset Tour :=
  (Finset.univ : Finset (Equiv.Perm Taxon)).image tourOfPermutation

/-- Twice the number of crossing undirected tour edges. -/
def crossings (c : Tour) (s : ℕ) : ℤ := ∑ p ∈ c, cut s p

def compatibleTours (i : SystemId) : Finset Tour :=
  allTours.filter (fun c => ∀ s ∈ system i, crossings c s = 4)

def rawCoefficient (i : SystemId) (p : Coord) : ℤ :=
  ∑ c ∈ compatibleTours i, if p ∈ c then 1 else 0

/-- The literal average of half-tour coefficients on ordered coordinates. -/
def canonicalCoefficient (i : SystemId) (p : Coord) : ℚ :=
  (rawCoefficient i p : ℚ) / (4 * (compatibleTours i).card)

def coefficients : Coefficients := rawCoefficient

def tableCoefficients (table : Fin 30 → Fin 25 → ℤ) : Coefficients :=
  fun i p => table i ⟨5 * p.1.val + p.2.val, by omega⟩

def score (a : Coefficients) (i : SystemId) (d : Coord → ℝ) : ℝ :=
  (∑ p, (a i p : ℝ) * d p) / 8

def integerScore (a : Coefficients) (i : SystemId) (d : Coord → ℤ) : ℤ :=
  ∑ p, a i p * d p

def splitMetric (i : SystemId) (w : ℕ → ℝ) (p : Coord) : ℝ :=
  ∑ s ∈ system i, w s * (cut s p : ℝ)

def gap (a : Coefficients) (i j : SystemId) (s : ℕ) : ℤ :=
  ∑ p, (a j p - a i p) * cut s p

def normDifference (a : Coefficients) (i j : SystemId) : ℤ :=
  ∑ p, |a j p - a i p|

def totalSignal (a : Coefficients) (i j : SystemId) : ℤ :=
  ∑ s ∈ system i, gap a i j s

def Certified (a : Coefficients) : Prop :=
  ∀ i j : SystemId, i ≠ j →
    (∀ s ∈ system i, 0 ≤ gap a i j s) ∧
    0 < normDifference a i j ∧ normDifference a i j ≤ 3 * totalSignal a i j

def HasRadius (a : Coefficients) (r : ℝ) : Prop :=
  ∀ (i : SystemId) (w : ℕ → ℝ) (m ε : ℝ) (d : Coord → ℝ), 0 < m →
    (∀ s ∈ system i, m ≤ w s) → 0 ≤ ε → ε < r * m →
    (∀ p, |d p - splitMetric i w p| ≤ ε) →
    ∀ j : SystemId, j ≠ i → score a i d < score a j d

def ExactThirdRadius (a : Coefficients) : Prop :=
  HasRadius a (1 / 3) ∧ ∀ r : ℝ, 1 / 3 < r → ¬HasRadius a r

def NormalizedStrictlyConsistent (a : Coefficients) : Prop :=
  ∀ (i : SystemId) (s : Fin 16), s.val ≠ 0 →
    (s.val ∈ system i → integerScore a i (cut s.val) = 8) ∧
    (s.val ∉ system i → 8 < integerScore a i (cut s.val))

def RelabellingInvariant (a : Coefficients) : Prop :=
  ∀ (π : Equiv.Perm Taxon) (i : SystemId), ∃ j : SystemId,
    system j = relabelSystem π (system i) ∧
    ∀ p : Coord, a j (π p.1, π p.2) = a i p

def StrictMetric (d : Coord → ℝ) : Prop :=
  (∀ i, d (i, i) = 0) ∧ (∀ i j, d (i, j) = d (j, i)) ∧
  (∀ i j, i ≠ j → 0 < d (i, j)) ∧
  ∀ i j k, i ≠ j → j ≠ k → i ≠ k → d (i, k) < d (i, j) + d (j, k)

def StrictMetricInt (d : Coord → ℤ) : Prop :=
  (∀ i, d (i, i) = 0) ∧ (∀ i j, d (i, j) = d (j, i)) ∧
  (∀ i j, i ≠ j → 0 < d (i, j)) ∧
  ∀ i j k, i ≠ j → j ≠ k → i ≠ k → d (i, k) < d (i, j) + d (j, k)

/-- Exact support recovery, restricted even to strict metric observations. -/
def ReconstructionHasRadius (reconstruct : (Coord → ℝ) → SystemId) (r : ℝ) : Prop :=
  ∀ (i : SystemId) (w : ℕ → ℝ) (m ε : ℝ) (d : Coord → ℝ), 0 < m →
    (∀ s ∈ system i, m ≤ w s) → 0 ≤ ε → ε < r * m →
    (∀ p, |d p - splitMetric i w p| ≤ ε) → StrictMetric d → reconstruct d = i

def witnessS : SystemId := 3
def witnessU : SystemId := 8

def weightsS3 (s : ℕ) : ℤ := if s = 1 then 4 else if s = 12 then 5 else 3
def weightsU3 (s : ℕ) : ℤ := if s = 3 then 5 else if s = 8 then 4 else 3
def weightsS (s : ℕ) : ℝ := (weightsS3 s : ℝ) / 3
def weightsU (s : ℕ) : ℝ := (weightsU3 s : ℝ) / 3

def metricS3 (p : Coord) : ℤ := ∑ s ∈ system witnessS, weightsS3 s * cut s p
def metricU3 (p : Coord) : ℤ := ∑ s ∈ system witnessU, weightsU3 s * cut s p
def midpoint6 (p : Coord) : ℤ := metricS3 p + metricU3 p
def midpoint (p : Coord) : ℝ := (midpoint6 p : ℝ) / 6

end CircularRadius

end
-- END SHARED DEFINITIONS

namespace CircularRadiusChallenge
open CircularRadius

theorem pair_radius_iff
    {P S : Type*} [Fintype P] [DecidableEq S]
    (edges : Finset S) (b : S → P → ℝ) (a : P → ℝ) (r : ℝ)
    (hgap : ∀ s ∈ edges, 0 ≤ ∑ p, a p * b s p)
    (hnorm : 0 < l1 a) :
    PairHasRadius edges b a r ↔ r * l1 a ≤ signal edges b a := by
  sorry

theorem linear_radius_iff_ratios
    {I P S : Type*} [Fintype P] [DecidableEq S]
    (edges : I → Finset S) (b : S → P → ℝ) (a : I → P → ℝ) (r : ℝ)
    (hgap : ∀ i j : I, i ≠ j → ∀ s ∈ edges i,
      0 ≤ ∑ p, (a j p - a i p) * b s p)
    (hnorm : ∀ i j : I, i ≠ j → 0 < l1 (fun p => a j p - a i p)) :
    LinearHasRadius edges b a r ↔
      ∀ i j : I, i ≠ j → r ≤
        signal (edges i) b (fun p => a j p - a i p) /
          l1 (fun p => a j p - a i p) := by
  sorry

theorem normalized_length (i : SystemId) (w : ℕ → ℝ) :
    score coefficients i (splitMetric i w) = ∑ s ∈ system i, w s := by
  sorry

theorem canonical_exact_third_radius : ExactThirdRadius coefficients := by
  sorry

theorem midpoint_error_bounds :
    (∀ p : Coord, |midpoint p - splitMetric witnessS weightsS p| ≤ 1 / 3) ∧
    (∀ p : Coord, |midpoint p - splitMetric witnessU weightsU p| ≤ 1 / 3) := by
  sorry

theorem midpoint_scores :
    score coefficients witnessS midpoint = 37 / 4 ∧
    score coefficients witnessU midpoint = 37 / 4 ∧
    ∀ i : SystemId, 37 / 4 ≤ score coefficients i midpoint := by
  sorry

theorem no_reconstruction_above_third
    (reconstruct : (Coord → ℝ) → SystemId) (r : ℝ) (hr : 1 / 3 < r) :
    ¬ReconstructionHasRadius reconstruct r := by
  sorry

theorem circular_radius_counterexample :
    orbit.card = 30 ∧
    (Finset.univ.image system = orbit) ∧ Function.Injective system ∧
    (∀ i : SystemId, (compatibleTours i).card = 2) ∧
    (∀ (i : SystemId) (p : Coord),
      (coefficients i p : ℚ) / 8 = canonicalCoefficient i p) ∧
    NormalizedStrictlyConsistent coefficients ∧ RelabellingInvariant coefficients ∧
    ExactThirdRadius coefficients ∧
    (∀ i j : SystemId, i ≠ j → 1 ≤ (system i \ system j).card) ∧
    (system witnessS \ system witnessU).card = 1 ∧ witnessS ≠ witnessU := by
  sorry

end CircularRadiusChallenge
