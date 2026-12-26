module
public import Mathlib

@[expose] public noncomputable section

open scoped BigOperators

namespace FixedTaxonLikelihood

variable {d m : ℕ}

abbrev Factors (d m : ℕ) := Fin m → MvPolynomial (Fin d) ℚ
abbrev Counts (m : ℕ) := Fin m → ℕ
abbrev Parameters (d : ℕ) := Fin d → ℝ

inductive Coord where
  | lower
  | upper
  | free
  deriving DecidableEq

def cube (d : ℕ) : Set (Parameters d) :=
  {x | ∀ i, x i ∈ Set.Icc 0 1}

def face (tag : Fin d → Coord) : Set (Parameters d) :=
  {x | ∀ i, match tag i with
    | .lower => x i = 0
    | .upper => x i = 1
    | .free => x i ∈ Set.Ioo 0 1}

def probability (p : Factors d m) (x : Parameters d) (s : Fin m) : ℝ :=
  MvPolynomial.eval₂ (algebraMap ℚ ℝ) x (p s)

def likelihood (p : Factors d m) (c : Counts m) (x : Parameters d) : ℝ :=
  ∏ s, probability p x s ^ c s

def logLikelihood (p : Factors d m) (c : Counts m) (x : Parameters d) : ℝ :=
  ∑ s, (c s : ℝ) * Real.log (probability p x s)

def cleared (p : Factors d m) (c : Counts m) (x : Parameters d) (i : Fin d) : ℝ :=
  ∑ s : Fin m, (c s : ℝ) *
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) x (MvPolynomial.pderiv i (p s)) *
    ∏ q ∈ Finset.univ.erase s, probability p x q

def stationary (p : Factors d m) (c : Counts m) (tag : Fin d → Coord) :
    Set (Parameters d) :=
  {x | x ∈ face tag ∧ (∀ s, 0 < probability p x s) ∧
    ∀ i, tag i = .free → cleared p c x i = 0}

end FixedTaxonLikelihood
