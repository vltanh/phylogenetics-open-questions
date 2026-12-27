module
public import Mathlib

@[expose] public section

namespace LikelihoodPadding

open scoped BigOperators

abbrev State (r : ℕ) := Fin r
abbrev MatrixR (r : ℕ) := Matrix (State r) (State r) ℝ

def Stochastic {r : ℕ} (P : MatrixR r) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1)

def ProbabilityVector {r : ℕ} (μ : State r → ℝ) : Prop :=
  (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i = 1)

structure MarkovMechanism (r n v s : ℕ) where
  root : Fin v
  leaf : Fin n ↪ Fin v
  src : Fin s → Fin v
  dst : Fin s → Fin v
  rootMass : State r → ℝ
  matrix : Fin s → MatrixR r
  rootDistribution : ProbabilityVector rootMass
  edgeStochastic : ∀ e, Stochastic (matrix e)

variable {r n v s : ℕ}

/-- Evaluation on a finite rooted graph, used on trees in the manuscript. -/
noncomputable def siteProbability (M : MarkovMechanism r n v s) (pattern : Fin n → State r) : ℝ := by
  classical
  exact ∑ a : Fin v → State r,
    if ∀ i, a (M.leaf i) = pattern i then
      M.rootMass (a M.root) * ∏ e, M.matrix e (a (M.src e)) (a (M.dst e))
    else 0

noncomputable def paddingExcess (N : ℕ) (D : ℝ) (constant : State r → ℝ) : ℝ :=
  (N : ℝ) * (Real.log D - Real.log (∏ i, constant i))

noncomputable def excess (N : ℕ) (D : ℝ) (M : MarkovMechanism r n v s)
    (sites : List (Fin n → State r)) : ℝ :=
  paddingExcess N D (fun a => siteProbability M (fun _ => a)) -
    (sites.map fun site => Real.log (siteProbability M site)).sum

/-- The label map at a hidden vertex sends a preferred root-to-vertex label
    to the common preferred leaf label. -/
def labelGauge (pathLabels common : Equiv.Perm (State r)) : Equiv.Perm (State r) :=
  pathLabels.symm.trans common

def relabelMatrix (P : MatrixR r) (fromGauge toGauge : Equiv.Perm (State r)) : MatrixR r :=
  fun a b => P (fromGauge.symm a) (toGauge.symm b)

def threshold (r N k S changes : ℕ) (D minRoot p d : ℚ) : ℚ :=
  D ^ N * minRoot ^ k * p ^ changes * d ^ (S * (r * N + k))

end LikelihoodPadding
