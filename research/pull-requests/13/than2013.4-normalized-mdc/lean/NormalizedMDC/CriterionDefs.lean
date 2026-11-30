module

public import NormalizedMDC.Defs
public import Mathlib.Algebra.BigOperators.Fin

/-! Canonical definitions shared by the mathematical proofs and the independent
Palomar Challenge. This module contains no mathematical result declarations. -/
@[expose] public section

noncomputable section

namespace NormalizedMDC
open Tree

/-- The correction uses weights 2 and 3 for caterpillar and balanced gene trees,
and 4 and 5 for caterpillar and balanced candidate species trees. -/
def correctedLoss (g : Tree) (s : Fin 15) : ℝ :=
  geneWeight 2 3 g * (if balanced (quartet s) then 5 else 4) * (dc g (quartet s) : ℝ)

def correctedScore (X Y : ℝ) (s : Fin 15) : ℝ := msc X Y (fun g => correctedLoss g s)

/-- Finite Kingman event law on the balanced species tree ((0,1),(2,3)). -/
def mscBalanced (X Y : ℝ) (f : Tree → ℝ) : ℝ :=
  let A := leaf 0; let B := leaf 1; let C := leaf 2; let D := leaf 3
  (1-X)*(1-Y) * f (node (node A B) (node C D)) +
  (1-X)*Y * finish3 (node A B) C D f +
  X*(1-Y) * finish3 (node C D) A B f +
  X*Y * finish4 A B C D f

def correctedBalancedScore (X Y : ℝ) (s : Fin 15) : ℝ :=
  mscBalanced X Y (fun g => correctedLoss g s)

def twoSidedCatScore (X Y a b c : ℝ) (s : Fin 15) : ℝ :=
  (if balanced (quartet s) then 1 else c) * score X Y a b s

def twoSidedBalScore (X Y a b c : ℝ) (s : Fin 15) : ℝ :=
  (if balanced (quartet s) then 1 else c) *
    mscBalanced X Y (fun g => geneWeight a b g * (dc g (quartet s) : ℝ))

/-- Exact probabilities of the 15 canonical gene topologies for a caterpillar source. -/
def catProbability (X Y : ℝ) : Fin 15 → ℝ := ![
  X*Y^3/18,
  X*Y*(3-2*Y^2)/18,
  X*Y^3/18,
  Y*(6-3*X-X*Y^2)/18,
  X*Y*(3-Y^2)/18,
  X*Y*(3-Y^2)/18,
  X*(Y^3-6*Y+6)/18,
  (X*Y^3+6*X*Y-12*X-12*Y+18)/18,
  X*(Y^3-6*Y+6)/18,
  X*Y^3/18,
  Y*(6-3*X-2*X*Y^2)/18,
  X*Y^3/18,
  X*Y^3/18,
  X*Y*(3-2*Y^2)/18,
  X*Y^3/18]

/-- Exact probabilities of the 15 canonical gene topologies for a balanced source. -/
def balProbability (X Y : ℝ) : Fin 15 → ℝ := ![
  X*(1-Y)/3+X*Y/18,
  X*Y/18,
  X*Y/18,
  (1-X)*(1-Y)+(1-X)*Y/3+X*(1-Y)/3+X*Y/9,
  X*Y/9,
  X*Y/9,
  X*Y/18,
  (1-X)*Y/3+X*Y/18,
  X*Y/18,
  X*Y/18,
  (1-X)*Y/3+X*Y/18,
  X*Y/18,
  X*(1-Y)/3+X*Y/18,
  X*Y/18,
  X*Y/18]

/-- Average corrected loss of a candidate on the first `n` sampled gene topologies. -/
def empiricalCorrected {Ω : Type*} (G : ℕ → Ω → Fin 15)
    (n : ℕ) (ω : Ω) (s : Fin 15) : ℝ :=
  (∑ i ∈ Finset.range n, correctedLoss (quartet (G i ω)) s) / n

/-- Empirical average of the original gene-shape weighted MDC criterion. -/
def empiricalWeighted {Ω : Type*} (G : ℕ → Ω → Fin 15) (a b : ℝ)
    (n : ℕ) (ω : Ω) (s : Fin 15) : ℝ :=
  (∑ i ∈ Finset.range n,
    geneWeight a b (quartet (G i ω)) * (dc (quartet (G i ω)) (quartet s) : ℝ)) / n

end NormalizedMDC
