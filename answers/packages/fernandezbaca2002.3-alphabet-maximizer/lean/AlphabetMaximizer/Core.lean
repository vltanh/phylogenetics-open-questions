import Mathlib

open scoped BigOperators

namespace AlphabetMaximizer

noncomputable section

abbrev Word (n q : Nat) := Fin n → Fin q
abbrev Summary := Nat × Nat
abbrev ChainSummary := Nat × ℝ

inductive Step
  | horizontal
  | vertical
  | diagonal
  deriving DecidableEq

def pathsOfLength : Nat → List (List Step)
  | 0 => [[]]
  | k + 1 =>
      (pathsOfLength k).flatMap fun path =>
        [Step.horizontal :: path, Step.vertical :: path, Step.diagonal :: path]

structure GridState where
  i : Nat
  j : Nat
  «matches» : Nat
  horizontal : Nat

def advance {n q : Nat} (s t : Word n q) (state : GridState) : Step → GridState
  | .horizontal => { state with j := state.j + 1, horizontal := state.horizontal + 1 }
  | .vertical => { state with i := state.i + 1 }
  | .diagonal =>
      let agree :=
        if hi : state.i < n then
          if hj : state.j < n then
            if s ⟨state.i, hi⟩ = t ⟨state.j, hj⟩ then 1 else 0
          else 0
        else 0
      { state with i := state.i + 1, j := state.j + 1, «matches» := state.«matches» + agree }

def summaries {n q : Nat} (s t : Word n q) : Finset Summary :=
  ((List.range (2 * n + 1)).flatMap fun k =>
    (pathsOfLength k).filterMap fun path =>
      let state := path.foldl (advance s t) ⟨0, 0, 0, 0⟩
      if state.i = n ∧ state.j = n then some (state.«matches», state.horizontal) else none).toFinset

def score (t : ℝ) (s : ChainSummary) : ℝ := (s.1 : ℝ) - t * s.2

def asReal (s : Summary) : ChainSummary := (s.1, (s.2 : ℝ))

def strictlyExposed (lower : ℝ) (available : Finset ChainSummary) (s : ChainSummary) : Prop :=
  ∃ t > lower, ∀ other ∈ available, other ≠ s → score t other < score t s

def exposed (lower : ℝ) (available : Finset ChainSummary) : Finset ChainSummary := by
  classical
  exact available.filter (strictlyExposed lower available)

def regions {n q : Nat} (s t : Word n q) : Nat :=
  (exposed (-1) ((summaries s t).image asReal)).card

def positiveRegions {n q : Nat} (s t : Word n q) : Nat :=
  (exposed 0 ((summaries s t).image asReal)).card

def uniformPairAverage (n q : Nat) (f : Word n q → Word n q → ℝ) : ℝ :=
  (∑ s : Word n q, ∑ t : Word n q, f s t) / (q : ℝ) ^ (2 * n)

def expectedRegions (n q : Nat) : ℝ :=
  uniformPairAverage n q fun s t => regions s t

def sparseScale (n q : Nat) : ℝ :=
  min (q : ℝ) ((n : ℝ) ^ 2 / q)

def eligibleScaleCount (n q s : Nat) : Nat := by
  classical
  exact ((Finset.range (n + 1)).filter fun j =>
    32 * (2 : ℝ) ^ (18 * j) * s * Real.sqrt q ≤ n).card

def positiveRegionProbability (n q : Nat) (threshold : ℝ) : ℝ := by
  classical
  exact uniformPairAverage n q fun first second =>
    if threshold ≤ (positiveRegions first second : ℝ) then 1 else 0

def IsMaximizingAlphabet (n q : Nat) : Prop :=
  2 ≤ q ∧ ∀ other : Nat, 2 ≤ other → expectedRegions n other ≤ expectedRegions n q

abbrev EqualityPattern (m : Nat) := Fin m → Fin m

def canonicalPattern {m : Nat} (pattern : EqualityPattern m) : Prop :=
  ∀ i : Fin m,
    (pattern i).val ≤
      (((Finset.univ : Finset (Fin m)).filter
        (fun j => j.val < i.val)).image pattern).card

def patternBlocks {m : Nat} (pattern : EqualityPattern m) : Nat :=
  (Finset.univ.image pattern).card

def firstWord {n : Nat} (pattern : EqualityPattern (2 * n)) : Word n (2 * n) :=
  fun i => pattern ⟨i.val, by have := i.isLt; omega⟩

def secondWord {n : Nat} (pattern : EqualityPattern (2 * n)) : Word n (2 * n) :=
  fun i => pattern ⟨n + i.val, by have := i.isLt; omega⟩

def partitionRegionTotal (n blocks : Nat) : Nat := by
  classical
  exact ∑ pattern ∈ (Finset.univ : Finset (EqualityPattern (2 * n))).filter
    (fun pattern => canonicalPattern pattern ∧ patternBlocks pattern = blocks),
    regions (firstWord pattern) (secondWord pattern)

def fallingFactorial (alphabet : ℝ) (blocks : Nat) : ℝ :=
  ∏ i ∈ Finset.range blocks, (alphabet - i)

def partitionMean (n : Nat) (alphabet : ℝ) : ℝ :=
  (∑ b ∈ Finset.range (2 * n + 1),
    (partitionRegionTotal n b : ℝ) * fallingFactorial alphabet b) / alphabet ^ (2 * n)

end

end AlphabetMaximizer
