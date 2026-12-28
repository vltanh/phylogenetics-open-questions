import Mathlib
import SequenceRebirth.SubsequenceDefs

noncomputable section
open scoped BigOperators Classical

namespace SequenceRebirth

/-- Stationary length probabilities on 0,...,L. -/
def binomialLength (L : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  (L.choose n : ℝ) * p ^ n * (1 - p) ^ (L - n)

/-- Forward length balance from independent single-residue deletions. -/
def deletionDrift (death : ℝ) (mass : ℕ → ℝ) (n : ℕ) : ℝ :=
  death * (n + 1) * mass (n + 1) - death * n * mass n

/-- Exact equilibrium-redraw hazard on the positive support of a target law. -/
def prescribedHazard (death kappa : ℝ) (mass : ℕ → ℝ) (n : ℕ) : ℝ :=
  kappa - death * n + death * (n + 1) * mass (n + 1) / mass n

def binomialHazard (L : ℕ) (death p : ℝ) (n : ℕ) : ℝ :=
  death * ((L : ℝ) - n) / (1 - p)

/-- Off-diagonal length-event rates; used only for distinct states. -/
def lengthEventRate (L : ℕ) (death p : ℝ) (i j : ℕ) : ℝ :=
  (if i = j + 1 then death * i else 0) +
    binomialHazard L death p i * binomialLength L p j

def growthExponent (death p : ℝ) : ℝ := death * p / (1 - p)
def globalExponent (L : ℕ) (death p : ℝ) : ℝ := death * L / (1 - p)

def surviveWeight (death p t : ℝ) : ℝ := Real.exp (growthExponent death p * t)
def eraseWeight (death p t : ℝ) : ℝ :=
  (1 - p) * (surviveWeight death p t - 1) / p
def globalWeight (L : ℕ) (death p t : ℝ) : ℝ :=
  Real.exp (-globalExponent L death p * t)

/-- Unnormalized weight of one specified subset of m survivors from n residues. -/
def subsetWeight (C A D : ℝ) (n m : ℕ) : ℝ :=
  if m ≤ n then C * A ^ m * D ^ (n - m) else 0

/-- Exact killed word kernel. -/
def noRebirthKernel {α β : Type*} (P : α → β → ℝ)
    (C A D : ℝ) (x : List α) (y : List β) : ℝ :=
  subsetWeight C A D x.length y.length * subseqScore P x y

def noRebirthSurvival (C A D : ℝ) (n : ℕ) : ℝ := C * (A + D) ^ n

/-- Explicit completed kernel, with newborns drawn from the equilibrium word law eta. -/
def rebirthKernel {α β : Type*} (P : α → β → ℝ)
    (C A D : ℝ) (eta : List β → ℝ) (x : List α) (y : List β) : ℝ :=
  noRebirthKernel P C A D x y + eta y * (1 - noRebirthSurvival C A D x.length)

def finiteWordAverage {α : Type*} [Fintype α]
    (L : ℕ) (mass f : List α → ℝ) : ℝ :=
  ∑ n ∈ Finset.range (L + 1), wordSum n (fun x => mass x * f x)

end SequenceRebirth
