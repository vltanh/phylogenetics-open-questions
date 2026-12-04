import Mathlib

open scoped BigOperators

namespace SignedFragments

noncomputable section

def flatten {A : Type*} (word : List (List A)) : List A := word.flatMap id

def raw {A I : Type*} (tokens : I → List (List A)) (i : I) : List A :=
  flatten (tokens i)

def assignPartition {Label Partition : Type*} [DecidableEq Partition]
    (labelings : Finset Label) (partition : Label → Partition) (coeff : Label → ℝ)
    (part : Partition) : ℝ :=
  ∑ mode ∈ labelings, if partition mode = part then coeff mode else 0

def projectionConvolution {Prefix Suffix O : Type*} [DecidableEq O]
    (prefixes : Finset Prefix) (suffixes : Finset Suffix)
    (emitPrefix : Prefix → O) (emitSuffix : Suffix → O) (append : O → O → O)
    (prefixMass : Prefix → ℝ) (suffixMass : Suffix → ℝ) (observed : O) : ℝ :=
  ∑ p ∈ prefixes, ∑ s ∈ suffixes,
    if append (emitPrefix p) (emitSuffix s) = observed then prefixMass p * suffixMass s else 0

def signedPrefixStep {I Step : Type*} [DecidableEq (I → ℕ)]
    (advances : Finset Step) (width : Step → I → ℕ)
    (weight : (I → ℕ) → Step → ℝ) (prefactor emptyCoeff : ℝ)
    (likelihood : (I → ℕ) → ℝ) (K : I → ℕ) : ℝ := by
  classical
  exact (((if K = (fun _ => 0) then prefactor else 0) -
    ∑ x ∈ advances,
      if ∀ i, width x i ≤ K i then
        weight K x * likelihood (fun i => K i - width x i)
      else 0)) / emptyCoeff

def oneFragmentPGF (rho s : ℝ) : ℝ := (1 - rho) * s / (1 - rho * s)

def pairAxisPGF (rho eta s : ℝ) : ℝ :=
  (1 - rho * s) / (1 - (rho + eta * (1 - rho)) * s)

end

end SignedFragments
