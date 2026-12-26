module

public import Mathlib

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace DLCoalPosterior

/-- Joint density for Yule waiting times at prescribed ordered birth instants,
followed by no further event before the end of the transformed edge. -/
def waitingDensity : ℕ → ℝ → List ℝ → ℝ → ℝ
  | k, previous, [], ending => Real.exp (-(k : ℝ) * (ending - previous))
  | k, previous, next :: rest, ending =>
      (k : ℝ) * Real.exp (-(k : ℝ) * (next - previous)) *
        waitingDensity (k + 1) next rest ending

/-- One coalescent segment is supplied with its pure-death lineage-count kernel. -/
abbrev CountKernel := ℕ → ℕ → ℝ
abbrev Config (n : ℕ) := Finset (Fin n)

def compatibleMerge {n : ℕ} (parent : Fin n → Option (Fin n))
    (active : Config n) (pair : Fin n × Fin n) : Option (Config n) :=
  let (l, r) := pair
  if l < r ∧ l ∈ active ∧ r ∈ active then
    match parent l, parent r with
    | some p, some q =>
        if p = q ∧ p ∉ active then some (insert p ((active.erase l).erase r)) else none
    | _, _ => none
  else none

def mergePath {n : ℕ} (parent : Fin n → Option (Fin n)) (a : Config n)
    (path : List (Fin n × Fin n)) : Option (Config n) :=
  path.foldl (fun acc pair => acc.bind fun state => compatibleMerge parent state pair) (some a)

def pairDenominator (i j : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc (j + 1) i, ((k.choose 2 : ℕ) : ℝ)

def legalPaths {n : ℕ} (parent : Fin n → Option (Fin n)) (a b : Config n) : ℕ :=
  (Finset.univ.filter (fun path : Fin (a.card - b.card) → Fin n × Fin n =>
    mergePath parent a (List.ofFn path) = some b)).card

def configurationKernel {n : ℕ} (parent : Fin n → Option (Fin n))
    (counts : CountKernel) (a b : Config n) : ℝ :=
  if b.card ≤ a.card then
    counts a.card b.card * (legalPaths parent a b : ℝ) / pairDenominator a.card b.card
  else 0

/-- The independent uniform pair contribution along a specified list of legal merges. -/
def pathPairWeight : ℕ → ℕ → ℝ
  | _, 0 => 1
  | i, r + 1 => ((i.choose 2 : ℕ) : ℝ)⁻¹ * pathPairWeight (i - 1) r

section Posterior

variable {History : Type*} [MeasurableSpace History]

def evidence (proposal : Measure History) (weight : History → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, weight x ∂proposal

def posterior (proposal : Measure History) (weight : History → ℝ≥0∞) : Measure History :=
  (evidence proposal weight)⁻¹ • proposal.withDensity weight

def acceptance (weight : History → ℝ≥0∞) (current candidate : History) : ℝ≥0∞ :=
  min 1 (weight candidate / weight current)

def step (proposal : Measure History) (weight : History → ℝ≥0∞)
    (current : History) : Measure History :=
  let moved := proposal.withDensity (acceptance weight current)
  moved + (1 - moved Set.univ) • Measure.dirac current

def after (proposal : Measure History) (weight : History → ℝ≥0∞) :
    ℕ → Measure History → Measure History
  | 0, initial => initial
  | k + 1, initial => (after proposal weight k initial).bind (step proposal weight)

def tv (left right : Measure History) : ℝ :=
  sSup {d : ℝ | ∃ s : Set History, MeasurableSet s ∧
    d = |(left s).toReal - (right s).toReal|}

end Posterior

end DLCoalPosterior
