import Mathlib

-- Independent definitions: this file imports no proof module.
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

namespace SimultaneousFactorsChallenge

open SimultaneousFactors

section
variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- Lemma 1; source-reviewed, uncompiled draft. -/
theorem split_identity (x : ι → κ → ℝ) (A B : Finset ι)
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B) :
    gain x A B = potential x A + potential x B - potential x (A ∪ B) := by
  sorry

end

section
variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- Lemma 1; source-reviewed, uncompiled draft. -/
theorem balance_gain (x : ι → κ → ℝ) (A B : Finset ι) :
    (∑ j, (balance x A B j) ^ 2) = gain x A B := by
  sorry

end

section
variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- Theorem 2; source-reviewed, uncompiled draft. -/
theorem refinement_score (x : ι → κ → ℝ) (t : Refinement ι) (h : t.Valid) :
    t.score x = (t.bins.map (potential x)).sum - potential x t.taxa := by
  sorry

end

section
variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- Theorem 2; source-reviewed, uncompiled draft. -/
theorem refinement_scatter_score (x : ι → κ → ℝ) (t : Refinement ι) (h : t.Valid) :
    t.score x = within x t.taxa - (t.bins.map (within x)).sum := by
  sorry

end

section
variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- Theorem 2; source-reviewed, uncompiled draft. -/
theorem order_independent (x : ι → κ → ℝ) (t u : Refinement ι)
    (ht : t.Valid) (hu : u.Valid) (hU : t.taxa = u.taxa) (hP : t.bins.Perm u.bins) :
    t.score x = u.score x := by
  sorry

end

section
variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- Theorem 3; source-reviewed, uncompiled draft. -/
theorem star_scatter_identity (x : ι → κ → ℝ) (U R : Finset ι) (hR : R ⊆ U) :
    starGain x U R = within x U - within x R := by
  sorry

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- Theorem 4; source-reviewed, uncompiled draft. -/
theorem graph_gap (R : Finset ι) (hR : R.Nonempty) :
    graphThreshold G R.card - starGain (graphFeatures G) Finset.univ R =
      2 * (missingPairs G R : ℝ) / R.card := by
  sorry

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- Theorem 4; source-reviewed, uncompiled draft. -/
theorem graph_threshold_iff (R : Finset ι) (hR : R.Nonempty) :
    graphThreshold G R.card ≤ starGain (graphFeatures G) Finset.univ R ↔ Clique G R := by
  sorry

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- Theorem 4; source-reviewed, uncompiled draft. -/
theorem clique_reduction (r : ℕ) (hr : 0 < r) :
    (∃ R : Finset ι, R.card = r ∧
      graphThreshold G r ≤ starGain (graphFeatures G) Finset.univ R) ↔
    ∃ R : Finset ι, R.card = r ∧ Clique G R := by
  sorry

end

section
variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- Theorem 5; source-reviewed, uncompiled draft. -/
theorem paired_counts_exact (x : ι → κ → ℝ)
    (hx : ∀ i j, x i j = 0 ∨ x i j = 1) (i : ι) (j : Bool × κ) :
    (pairedCounts x i j = 1 ∨ pairedCounts x i j = 2) ∧
    Real.log (pairedCounts x i j) = pairedLog x i j := by
  sorry

end

section
variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- Theorem 5; source-reviewed, uncompiled draft. -/
theorem paired_balance_zero_mean (x : ι → κ → ℝ) (A B : Finset ι)
    (hA : A.Nonempty) (hB : B.Nonempty) (j : κ) :
    balance (pairedLog x) A B (true, j) + balance (pairedLog x) A B (false, j) = 0 := by
  sorry

end

section
variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- Theorem 5; source-reviewed, uncompiled draft. -/
theorem paired_regression_gain (x : ι → κ → ℝ) (A B : Finset ι)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    (∀ c : ℝ, rss (balance (pairedLog x) A B) (fun _ => 0) ≤
      rss (balance (pairedLog x) A B) (fun _ => c)) ∧
    (∀ fitted : Bool × κ → ℝ,
      rss (balance (pairedLog x) A B) (balance (pairedLog x) A B) ≤
      rss (balance (pairedLog x) A B) fitted) ∧
    rss (balance (pairedLog x) A B) (fun _ => 0) -
      rss (balance (pairedLog x) A B) (balance (pairedLog x) A B) =
      gain (pairedLog x) A B := by
  sorry

end

section
variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- Theorem 5; source-reviewed, uncompiled draft. -/
theorem paired_star_gain (x : ι → κ → ℝ) (U R : Finset ι) (hR : R ⊆ U) :
    starGain (pairedLog x) U R = 2 * (Real.log 2) ^ 2 * starGain x U R := by
  sorry

end

section
variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- Theorem 5; source-reviewed, uncompiled draft. -/
theorem row_normalization (X : ι → κ → ℝ) (s : κ → ℝ)
    (hX : ∀ i j, 0 < X i j) (hs : ∀ j, 0 < s j)
    (U R : Finset ι) (hR : R ⊆ U) :
    starGain (fun i j => Real.log (X i j / s j)) U R =
      starGain (fun i j => Real.log (X i j)) U R := by
  sorry

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- Theorem 5; source-reviewed, uncompiled draft. -/
theorem positive_count_clique_reduction (r : ℕ) (hr : 0 < r) :
    (∃ R : Finset ι, R.card = r ∧
      2 * (Real.log 2) ^ 2 * graphThreshold G r ≤
        starGain (fun i j => Real.log (pairedCounts (graphFeatures G) i j)) Finset.univ R) ↔
    ∃ R : Finset ι, R.card = r ∧ Clique G R := by
  sorry

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- Theorem 5; source-reviewed, uncompiled draft. -/
theorem count_table_size :
    Fintype.card (Bool × (Bool × (ι × ι))) = 4 * (Fintype.card ι) ^ 2 := by
  sorry

end

section

/-- Theorem 6; source-reviewed, uncompiled draft. -/
theorem consecutive_window_optimal (x : ℕ → ℝ) (hx : Monotone x)
    (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n) :
    ∃ a : ℕ, a + r ≤ n ∧ ∀ R ∈ candidates n r,
      scatter x (Finset.Ico a (a + r)) ≤ scatter x R := by
  sorry

end

section

/-- Theorem 6; source-reviewed, uncompiled draft. -/
theorem rank_one_star {κ : Type*} [Fintype κ] (x : ℕ → ℝ)
    (a b : κ → ℝ) (U R : Finset ℕ) (hR : R ⊆ U) :
    starGain (fun i j => a j * x i + b j) U R =
      (∑ j, (a j) ^ 2) * (scatter x U - scatter x R) := by
  sorry

end

section

/-- Theorem 6; source-reviewed, uncompiled draft. -/
theorem rank_one_window_optimal {κ : Type*} [Fintype κ]
    (x : ℕ → ℝ) (hx : Monotone x) (a b : κ → ℝ)
    (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n) :
    ∃ t : ℕ, t + r ≤ n ∧ ∀ R ∈ candidates n r,
      starGain (fun i j => a j * x i + b j) (Finset.range n) R ≤
      starGain (fun i j => a j * x i + b j) (Finset.range n) (Finset.Ico t (t + r)) := by
  sorry

end

section

/-- Theorem 7; source-reviewed, uncompiled draft. -/
theorem strict_greedy_counterexample :
    uniqueRemoval exampleEffects {0, 1, 2, 3, 4} 4 ∧
    uniqueRemoval exampleEffects {0, 1, 2, 3} 3 ∧
    scalarStarGain exampleEffects 5 {0, 1, 2} = 152 / 15 ∧
    scalarStarGain exampleEffects 5 {2, 3, 4} = 54 / 5 ∧
    scalarStarGain exampleEffects 5 {0, 1, 2} <
      scalarStarGain exampleEffects 5 {2, 3, 4} := by
  sorry

end

end SimultaneousFactorsChallenge
