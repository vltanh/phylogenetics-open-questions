import Mathlib

/-!
Finite definitions used in the probability and overlap components of the paper.
These definitions do not define the TKF91 CTMC. See COVERAGE.md for the exact boundary.
-/
namespace IndelSpectra

noncomputable section
open scoped BigOperators

/-- Mass of a finite set under a real nonnegative weight function. -/
def mass {Ω : Type*} (s : Finset Ω) (p : Ω → ℝ) : ℝ := ∑ x ∈ s, p x

/-- A finite mixture of conditional point masses. -/
def mixtureMass {Ω : Type*} (s : Finset Ω) (p k : Ω → ℝ) : ℝ :=
  ∑ x ∈ s, p x * k x

/-- The exact fair-binomial point probability. -/
def fairBinomial (n k : ℕ) : ℝ := (n.choose k : ℝ) / (2 : ℝ)^n

/-- Distance from the lower mode after reflecting a binomial coordinate upward. -/
def binomialRadius (n r : ℕ) : ℕ := max r (n-r) - n/2

/-- Explicit loss in the central-binomial exponential lower bound. -/
def binomialPenalty (n r : ℕ) : ℝ :=
  4*(binomialRadius n r : ℝ)*((binomialRadius n r : ℝ)+1)/(n : ℝ)

/-- Common point-mass bound when trials are at most `M` and the penalty at most `A`. -/
def binomialLower (M : ℕ) (A : ℝ) : ℝ :=
  Real.exp (-A)/(2*Real.sqrt ((M : ℝ)+1))

/-- Product of the independent coordinate-binomial point probabilities. -/
def coinKernel {ι : Type*} [Fintype ι] (n r : ι → ℕ) : ℝ :=
  ∏ j, fairBinomial (n j) (r j)

/-- The genuine finite outcome space of independent binomial coordinates. -/
abbrev BinomialOutcome {ι : Type*} (n : ι → ℕ) := ∀ j, Fin (n j + 1)

def binomialOutcomeWeight {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (z : BinomialOutcome n) : ℝ := ∏ j, fairBinomial (n j) (z j).val

def shiftedBinomialPoint {ι : Type*} (n : ι → ℕ) (b : ι → ℤ)
    (z : BinomialOutcome n) : ι → ℤ := fun j => b j + ((z j).val : ℤ)

/-- Literal pushforward mass of independent binomial counts plus an integer baseline. -/
def shiftedBinomialMass {ι : Type*} [Fintype ι] (n : ι → ℕ) (b y : ι → ℤ) : ℝ := by
  classical
  exact ∑ z : BinomialOutcome n,
    if shiftedBinomialPoint n b z = y then binomialOutcomeWeight n z else 0

def shiftedBinomialSupport {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (b : ι → ℤ) : Finset (ι → ℤ) := by
  classical
  exact Finset.univ.image (shiftedBinomialPoint n b)

def shiftedBinomialMixtureSupport {Ω ι : Type*} [Fintype ι]
    (s : Finset Ω) (n : Ω → ι → ℕ) (b : Ω → ι → ℤ) : Finset (ι → ℤ) := by
  classical
  exact s.biUnion (fun x => shiftedBinomialSupport (n x) (b x))

/-- Event mass for a summable, possibly unbounded revealed-history law. -/
def countableMass {Ω : Type*} (p : Ω → ℝ) (A : Ω → Prop) : ℝ := by
  classical
  exact ∑' x, if A x then p x else 0

def countableShiftedMass {Ω ι : Type*} [Fintype ι] (p : Ω → ℝ)
    (n : Ω → ι → ℕ) (b : Ω → ι → ℤ) (y : ι → ℤ) : ℝ :=
  ∑' x, p x * shiftedBinomialMass (n x) (b x) y

/-- Common mass on a finite set. The full countable overlap is its supremum. -/
def overlapOn {Ω : Type*} (s : Finset Ω) (p q : Ω → ℝ) : ℝ :=
  ∑ x ∈ s, min (p x) (q x)

/-- Error-sum contribution of a randomized binary test, with output-2 probability t. -/
def testErrorOn {Ω : Type*} (s : Finset Ω) (p q t : Ω → ℝ) : ℝ :=
  ∑ x ∈ s, (p x * t x + q x * (1 - t x))

/-- Pointwise mass extracted at each member of a finite list of atom slots. -/
def extracted {Ω J : Type*} [DecidableEq Ω] [Fintype J]
    (atom : J → Ω) (α : ℝ) (x : Ω) : ℝ :=
  ∑ j, if atom j = x then α else 0

end
end IndelSpectra
