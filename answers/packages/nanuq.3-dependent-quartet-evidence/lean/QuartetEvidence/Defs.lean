module

public import Mathlib

@[expose] public section

/-! Finite-history definitions for exact dependent-quartet evidence.
Histories are stored newest observation first. A transition law is on the complete
next locus, so its coordinates may be arbitrarily dependent. -/

noncomputable section
open scoped BigOperators

-- BEGIN SHARED DEFINITIONS
namespace QuartetEvidence

/-- Finite expectation, with the law specified separately. -/
def avg {Ω : Type*} [Fintype Ω] (p f : Ω → ℝ) : ℝ := ∑ x, p x * f x

/-- Probability mass of one quartet category in a whole-locus distribution. -/
def mass {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (label : Ω → Fin 3)
    (i : Fin 3) : ℝ := ∑ x, if label x = i then p x else 0

/-- The three possible equality axes of a concordance factor. -/
def first : Fin 3 → Fin 3 | 0 => 0 | 1 => 0 | 2 => 1
def second : Fin 3 → Fin 3 | 0 => 1 | 1 => 2 | 2 => 2

/-- A pair-contrast bet; a zero bet also implements skipping a whole locus. -/
def multiplier (b : ℝ) (i j z : Fin 3) : ℝ :=
  1 + b * ((if z = i then 1 else 0) - (if z = j then 1 else 0))

/-- Uniform-beta predictive bet after `a` plus and `b` minus observations. -/
def betaBet (a b : ℕ) : ℝ := ((a : ℝ) - b) / (a + b + 2)

/-- Real factorial, used only to state the exact evidence value. -/
def rfact : ℕ → ℝ | 0 => 1 | n + 1 => (n + 1) * rfact n

/-- Uniform-beta likelihood ratio for two category counts. -/
def pairCapital (a b : ℕ) : ℝ :=
  (2 : ℝ) ^ (a + b) * rfact a * rfact b / rfact (a + b + 1)

/-- Counts from a predictably selected sequence of complete loci. -/
def pairCounts {Ω : Type*} (label : Ω → Fin 3) (axis : Fin 3)
    (use : List Ω → Bool) : List Ω → ℕ × ℕ
  | [] => (0, 0)
  | x :: h =>
    let c := pairCounts label axis use h
    if use h then
      if label x = first axis then (c.1 + 1, c.2)
      else if label x = second axis then (c.1, c.2 + 1)
      else c
    else c

/-- The exact strategy used by the count implementation. -/
def betaStrategy {Ω : Type*} (label : Ω → Fin 3) (axis : Fin 3)
    (use : List Ω → Bool) (h : List Ω) : ℝ :=
  if use h then betaBet (pairCounts label axis use h).1 (pairCounts label axis use h).2
  else 0

/-- All factors for an axis; `bet h` is chosen before seeing the next locus. -/
def factor {Ω : Type*} (label : Ω → Fin 3) (axis : Fin 3)
    (bet : List Ω → ℝ) (h : List Ω) (x : Ω) : ℝ :=
  multiplier (bet h) (first axis) (second axis) (label x)

/-- Multiplicative wealth, initialized at one. -/
def wealth {Ω : Type*} (f : List Ω → Ω → ℝ) : List Ω → ℝ
  | [] => 1
  | x :: h => wealth f h * f h x

/-- Evidence against the union of the three equality axes. -/
def cutEvidence {Ω : Type*} (label : Ω → Fin 3)
    (bet : Fin 3 → List Ω → ℝ) (h : List Ω) : ℝ :=
  min (wealth (factor label 0 (bet 0)) h)
    (min (wealth (factor label 1 (bet 1)) h)
      (wealth (factor label 2 (bet 2)) h))

/-- Exact finite expectation at a common stopping rule, with a forced horizon. -/
def stopped {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (stop : List Ω → Bool) (pay : List Ω → ℝ) : ℕ → List Ω → ℝ
  | 0, h => pay h
  | n + 1, h => if stop h then pay h else ∑ x, p h x * stopped p stop pay n (x :: h)

/-- Probability of hitting an event by the finite horizon. -/
def hitProb {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (event : List Ω → Bool) : ℕ → List Ω → ℝ
  | 0, h => if event h then 1 else 0
  | n + 1, h => if event h then 1 else ∑ x, p h x * hitProb p event n (x :: h)

/-- False discovery proportion, zero when the rejection set is empty. -/
def fdp {Q : Type*} [DecidableEq Q] (nulls rejected : Finset Q) : ℝ :=
  ((rejected ∩ nulls).card : ℝ) / max 1 (rejected.card : ℝ)

/-- The self-consistency inequality satisfied by e-BH rejections. -/
def SelfConsistent {Q : Type*} [DecidableEq Q] (m : ℕ) (α : ℝ)
    (e : Q → ℝ) (rejected : Finset Q) : Prop :=
  ∀ q ∈ rejected, (m : ℝ) ≤ α * rejected.card * e q

/-- Candidate e-BH threshold set at proposed rejection count `k`. -/
def thresholdSet {Q : Type*} [DecidableEq Q] (all : Finset Q)
    (α : ℝ) (e : Q → ℝ) (k : ℕ) : Finset Q := by
  classical
  exact all.filter (fun q => (all.card : ℝ) ≤ α * k * e q)

/-- The probability simplex for one quartet. -/
def ProbVector (p : Fin 3 → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- The complete cut null, including all three axes and their common star. -/
def CutVector (p : Fin 3 → ℝ) : Prop := ∃ axis, p (first axis) = p (second axis)

/-- An equality axis valid conditionally on the entire past, at every history. -/
def AxisNull {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (label : Ω → Fin 3) (axis : Fin 3) : Prop :=
  ∀ h, mass (p h) label (first axis) = mass (p h) label (second axis)

end QuartetEvidence
-- END SHARED DEFINITIONS
