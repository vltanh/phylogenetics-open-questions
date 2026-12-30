import Mathlib

/-! Definitions shared literally by the library and independent Palomar Challenge. -/

-- BEGIN SHARED DEFINITIONS
namespace ScalarSupport

noncomputable section

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

def Cube (s : Finset ι) (x : ι → ℝ) : Prop :=
  ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1

def Ratios (s : Finset ι) (a : ι → ℝ) : Prop :=
  ∀ i ∈ s, 1 ≤ a i

def factor (a x : ℝ) : ℝ := 1 + (a - 1) * x

def totalProduct (s : Finset ι) (a : ι → ℝ) : ℝ :=
  ∏ i ∈ s, a i

def leftProduct (s : Finset ι) (a x : ι → ℝ) : ℝ :=
  ∏ i ∈ s, factor (a i) (x i)

def rightProduct (s : Finset ι) (a x : ι → ℝ) : ℝ :=
  ∏ i ∈ s, factor (a i) (1 - x i)

def otherEvidence (s : Finset ι) (a x : ι → ℝ) : ℝ :=
  leftProduct s a x + rightProduct s a x

def support (C : ℝ) (s : Finset ι) (a x : ι → ℝ) : ℝ :=
  C / (C + otherEvidence s a x)

def corner (b : ι → Bool) (i : ι) : ℝ := if b i then 1 else 0

/-- A literal partition of the indexed factors into two equal products. -/
def Balanced (s : Finset ι) (a : ι → ℝ) : Prop :=
  ∃ b : ι → Bool,
    (∏ i ∈ s.filter (fun i => b i = true), a i) =
    (∏ i ∈ s.filter (fun i => b i = false), a i)

/-- MSC quartet probabilities at signal u = 1 - exp(-d). -/
def mscProb (u : ℝ) (t j : Fin 3) : ℝ :=
  (1 - u) / 3 + if j = t then u else 0

/-- Observation likelihood; q is the gene-topology posterior under a uniform prior. -/
def observedProb (u : ℝ) (q : Fin 3 → ℝ) (t : Fin 3) : ℝ :=
  ∑ j : Fin 3, q j * mscProb u t j

def profileProb (s : Finset ι) (u : ℝ) (q : ι → Fin 3 → ℝ) (t : Fin 3) : ℝ :=
  ∏ i ∈ s, observedProb u (q i) t

/-- Equal prior probabilities on the three species topologies, with known u. -/
def localPosterior (s : Finset ι) (u : ℝ) (q : ι → Fin 3 → ℝ) : ℝ :=
  profileProb s u q 0 / (∑ t : Fin 3, profileProb s u q t)

def ProbabilityVector (q : Fin 3 → ℝ) : Prop :=
  (∀ j, 0 ≤ q j) ∧ (∑ j : Fin 3, q j) = 1

/-- A two-outcome observation experiment realizing the specified normalized likelihood. -/
def binaryChannel (q : Fin 3 → ℝ) (j : Fin 3) (y : Bool) : ℝ :=
  if y then q j else 1 - q j

def fullProfile (r x : ι → ℝ) (i : ι) : Fin 3 → ℝ :=
  ![r i, (1 - r i) * x i, (1 - r i) * (1 - x i)]

def alternativeLo (r : ℝ) : ℝ := max 0 (1 - 2 * r)

def alternativeHi (r : ℝ) : ℝ := min r (1 - r)

def intervalProfile (r l h x : ι → ℝ) (i : ι) : Fin 3 → ℝ :=
  ![r i, l i + (h i - l i) * x i, l i + (h i - l i) * (1 - x i)]

def baseline (u l : ℝ) : ℝ := (1 - u) + 3 * u * l

def signal (M : ℝ) : ℝ := M / (M + 3)

def reportedSupport (M a : ℝ) : ℝ := 1 - (a - 1) / M

def scalarProfile (M : ℝ) (a x : ι → ℝ) (i : ι) : Fin 3 → ℝ :=
  ![reportedSupport M (a i), (a i - 1) / M * x i,
    (a i - 1) / M * (1 - x i)]

def mainEvidence (s : Finset ι) (M : ℝ) (a : ι → ℝ) : ℝ :=
  ∏ i ∈ s, (M + 2 - a i)

end

end ScalarSupport
-- END SHARED DEFINITIONS
