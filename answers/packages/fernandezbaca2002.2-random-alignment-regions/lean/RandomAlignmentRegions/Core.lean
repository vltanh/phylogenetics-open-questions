import Mathlib

open scoped BigOperators
open Filter MeasureTheory

namespace RandomAlignmentRegions

noncomputable section

abbrev Word (n q : Nat) := Fin n → Fin q
abbrev Summary := Nat × Nat
abbrev Point := ℝ × ℝ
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

def longest {n q : Nat} (s t : Word n q) : Nat :=
  (summaries s t).sup Prod.fst

def matchPoints {n q : Nat} (s t : Word n q) : List Point := by
  classical
  exact (((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => s p.1 = t p.2)).image
    (fun p => (((p.1.val + 1 : Nat) : ℝ) / n, ((p.2.val + 1 : Nat) : ℝ) / n))).toList

def coordinateIncrease (a b : Point) : Prop := a.1 < b.1 ∧ a.2 < b.2

def chains (points : List Point) : List (List Point) := by
  classical
  exact (points.permutations.flatMap List.sublists).filter (List.Pairwise coordinateIncrease)

def offset (p : Point) : ℝ := p.1 - p.2

def variation (previous : ℝ) : List Point → ℝ
  | [] => |previous|
  | first :: rest => |offset first - previous| + variation (offset first) rest

def gapCost (chain : List Point) : ℝ := variation 0 chain / 2

def pointRegions (points : List Point) : Nat := by
  classical
  exact (exposed 0 (((chains points).map (fun c => (c.length, gapCost c))).toFinset)).card

def uniformPairAverage (n q : Nat) (f : Word n q → Word n q → ℝ) : ℝ :=
  (∑ s : Word n q, ∑ t : Word n q, f s t) / (q : ℝ) ^ (2 * n)

def expectedRegions (n q : Nat) : ℝ :=
  uniformPairAverage n q fun s t => regions s t

def regionMass (n q r : Nat) : ℝ := by
  classical
  exact uniformPairAverage n q fun s t => if regions s t = r then 1 else 0

def regionTail (n q r : Nat) : ℝ := by
  classical
  exact uniformPairAverage n q fun s t => if r ≤ regions s t then 1 else 0

def tailThreshold (n r : Nat) : Nat :=
  max r ((r ^ 3 + 32 * n - 1) / (32 * n))

def cube (m : Nat) : Set (Fin m → Point) :=
  {points | ∀ i, 0 ≤ (points i).1 ∧ (points i).1 ≤ 1 ∧
    0 ≤ (points i).2 ∧ (points i).2 ≤ 1}

def conditionalMass (m r : Nat) : ℝ :=
  (volume (cube m ∩ {points | 1 + pointRegions (List.ofFn points) = r})).toReal

def poissonMass (intensity : ℝ) (r : Nat) : ℝ :=
  ∑' m : Nat, Real.exp (-intensity) * intensity ^ m / (m.factorial : ℝ) * conditionalMass m r

def poissonMean (intensity : ℝ) : ℝ :=
  ∑' r : Nat, (r : ℝ) * poissonMass intensity r

end

end RandomAlignmentRegions
