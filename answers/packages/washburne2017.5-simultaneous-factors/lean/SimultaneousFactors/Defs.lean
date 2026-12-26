import Mathlib

/-! Definitions shared verbatim with the independent Palomar Challenge. -/

-- BEGIN SHARED DEFINITIONS
noncomputable section
open scoped BigOperators

namespace SimultaneousFactors

variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

def potential (x : ι → κ → ℝ) (S : Finset ι) : ℝ :=
  ∑ j, (∑ i ∈ S, x i j) ^ 2 / (S.card : ℝ)

def energy (x : ι → κ → ℝ) (S : Finset ι) : ℝ :=
  ∑ j, ∑ i ∈ S, (x i j) ^ 2

def within (x : ι → κ → ℝ) (S : Finset ι) : ℝ :=
  energy x S - potential x S

def gain (x : ι → κ → ℝ) (A B : Finset ι) : ℝ :=
  ((A.card : ℝ) * B.card / (A.card + B.card)) *
    ∑ j, ((∑ i ∈ A, x i j) / A.card - (∑ i ∈ B, x i j) / B.card) ^ 2

def balance (x : ι → κ → ℝ) (A B : Finset ι) : κ → ℝ :=
  fun j => Real.sqrt ((A.card : ℝ) * B.card / (A.card + B.card)) *
    ((∑ i ∈ A, x i j) / A.card - (∑ i ∈ B, x i j) / B.card)

def rss (observed fitted : κ → ℝ) : ℝ :=
  ∑ j, (observed j - fitted j) ^ 2

/-- A binary history of bin refinements, not an assumption about a binary phylogeny. -/
inductive Refinement (ι : Type*) where
  | leaf : Finset ι → Refinement ι
  | split : Refinement ι → Refinement ι → Refinement ι

namespace Refinement

def taxa : Refinement ι → Finset ι
  | .leaf S => S
  | .split l r => l.taxa ∪ r.taxa

def bins : Refinement ι → List (Finset ι)
  | .leaf S => [S]
  | .split l r => l.bins ++ r.bins

def Valid : Refinement ι → Prop
  | .leaf S => S.Nonempty
  | .split l r => l.Valid ∧ r.Valid ∧ Disjoint l.taxa r.taxa

def score (x : ι → κ → ℝ) : Refinement ι → ℝ
  | .leaf _ => 0
  | .split l r => gain x l.taxa r.taxa + l.score x + r.score x

end Refinement

/-- The final-bin objective of the star cut leaving precisely `R` at the centre. -/
def starGain (x : ι → κ → ℝ) (U R : Finset ι) : ℝ :=
  (∑ i ∈ U \ R, potential x {i}) + potential x R - potential x U

def scalarMean (x : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  (∑ i ∈ S, x i) / S.card

def scalarCost (x : ℕ → ℝ) (S : Finset ℕ) (c : ℝ) : ℝ :=
  ∑ i ∈ S, (x i - c) ^ 2

def scatter (x : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  (∑ i ∈ S, (x i) ^ 2) - (∑ i ∈ S, x i) ^ 2 / S.card

def span (S : Finset ℕ) : ℕ :=
  if h : S.Nonempty then S.max' h - S.min' h else 0

def candidates (n r : ℕ) : Finset (Finset ℕ) :=
  (Finset.range n).powersetCard r

def scalarStarGain (x : ℕ → ℝ) (n : ℕ) (R : Finset ℕ) : ℝ :=
  scatter x (Finset.range n) - scatter x R

def removalGain (x : ℕ → ℝ) (S : Finset ℕ) (i : ℕ) : ℝ :=
  scatter x S - scatter x (S.erase i)

def uniqueRemoval (x : ℕ → ℝ) (S : Finset ℕ) (i : ℕ) : Prop :=
  i ∈ S ∧ ∀ j ∈ S, j ≠ i → removalGain x S j < removalGain x S i

def exampleEffects (i : ℕ) : ℝ :=
  if i = 0 then 0 else if i = 1 then 0 else if i = 2 then 2
  else if i = 3 then 3 else 4

section Graph

variable [Fintype ι] (G : SimpleGraph ι) [DecidableRel G.Adj]

def delta (i a : ι) : ℝ := if i = a then 1 else 0

/-- Two coordinates per ordered pair: shared and private. -/
def graphFeatures (i : ι) (c : Bool × (ι × ι)) : ℝ :=
  if c.1 then
    if G.Adj c.2.1 c.2.2 then 0 else delta i c.2.1
  else
    delta i c.2.1 + if G.Adj c.2.1 c.2.2 then delta i c.2.2 else 0

/-- Ordered edges, so every undirected edge is counted twice. -/
def directedEdges (R : Finset ι) : ℕ :=
  ∑ a ∈ R, ∑ b ∈ R, if G.Adj a b then 1 else 0

def missingPairs (R : Finset ι) : ℕ :=
  ∑ a ∈ R, ∑ b ∈ R, if a ≠ b ∧ ¬G.Adj a b then 1 else 0

def Clique (R : Finset ι) : Prop :=
  ∀ a ∈ R, ∀ b ∈ R, a ≠ b → G.Adj a b

def graphThreshold (r : ℕ) : ℝ :=
  2 * (Fintype.card ι : ℝ) * (Fintype.card ι - r) + 2 * (r - 1 : ℝ) -
    2 * directedEdges G Finset.univ / Fintype.card ι

end Graph

/-- Paired rows of log-counts; columns of the underlying binary matrix are taxa. -/
def pairedLog (x : ι → κ → ℝ) (i : ι) (j : Bool × κ) : ℝ :=
  if j.1 then Real.log 2 * (1 - x i j.2) else Real.log 2 * x i j.2

def pairedCounts (x : ι → κ → ℝ) (i : ι) (j : Bool × κ) : ℝ :=
  if j.1 then (if x i j.2 = 1 then 1 else 2)
  else (if x i j.2 = 1 then 2 else 1)

end SimultaneousFactors
-- END SHARED DEFINITIONS
