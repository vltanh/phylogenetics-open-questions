module

public import Mathlib

@[expose] public section

open scoped BigOperators
open Filter MeasureTheory Set

namespace ArbitraryBirth

/-- The natural index j specifies a birth adding j+1 sites. -/
structure Rates where
  birth : ℕ → ℝ
  total : ℝ
  death : ℝ
  birth_nonneg : ∀ j, 0 ≤ birth j
  birth_hasSum : HasSum birth total
  death_pos : 0 < death

abbrev Prefix := Option ℕ

def active (rates : Rates) (retained : Prefix) (j : ℕ) : ℝ :=
  match retained with
  | none => rates.birth j
  | some size => if j < size then rates.birth j else 0

noncomputable def birthSeries (rates : Rates) (retained : Prefix) (z : ℂ) : ℂ :=
  ∑' j : ℕ, (active rates retained j : ℂ) * z ^ (j + 1)

noncomputable def immigrationField (rates : Rates) (retained : Prefix) (z : ℂ) : ℂ :=
  birthSeries rates retained z - rates.total

noncomputable def branchingField (rates : Rates) (retained : Prefix) (z : ℂ) : ℂ :=
  rates.death * (1 - z) + z * immigrationField rates retained z

abbrev State (K : ℕ) := Fin (K + 1) × Bool

def slots (immortal : Bool) (n : ℕ) : ℕ :=
  n + if immortal then 1 else 0

def founderCount (founder : Bool) : ℕ :=
  if founder then 1 else 0

def leaveRate (rates : Rates) (immortal : Bool) (n : ℕ) : ℝ :=
  (n : ℝ) * rates.death + (slots immortal n : ℝ) * rates.total

noncomputable def jumpRate (rates : Rates) (retained : Prefix) (immortal : Bool)
    (n m : ℕ) (hasFounder retainsFounder : Bool) : ℝ :=
  if m > n ∧ retainsFounder = hasFounder then
    (slots immortal n : ℝ) * active rates retained (m - n - 1)
  else if m + 1 = n then
    if retainsFounder = hasFounder then
      ((n - founderCount hasFounder : ℕ) : ℝ) * rates.death
    else if hasFounder ∧ !retainsFounder then rates.death
    else 0
  else 0

noncomputable def generator (rates : Rates) (retained : Prefix) (immortal : Bool)
    (K : ℕ) : Matrix (State K) (State K) ℝ :=
  fun x y => if x = y then -leaveRate rates immortal x.1.val
    else jumpRate rates retained immortal x.1.val y.1.val x.2 y.2

noncomputable def poissonWeight (mean : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-mean) * mean ^ j / j.factorial

noncomputable def finiteKernel (rates : Rates) (retained : Prefix) (immortal : Bool)
    (K : ℕ) (t : ℝ) (n m : ℕ) (initial final : Bool) : ℝ := by
  classical
  exact if hn : n < K + 1 then
    if hm : m < K + 1 then
      let omega := 1 + leaveRate rates immortal K
      let step := 1 + omega⁻¹ • generator rates retained immortal K
      ∑' j : ℕ, poissonWeight (omega * t) j * (step ^ j) (⟨n, hn⟩, initial) (⟨m, hm⟩, final)
    else 0
  else 0

noncomputable def minimalKernel (rates : Rates) (retained : Prefix) (immortal : Bool)
    (t : ℝ) (n m : ℕ) (initial final : Bool) : ℝ :=
  ⨆ K : ℕ, finiteKernel rates retained immortal K t n m initial final

inductive Mark
  | immortal
  | survives
  | dead

noncomputable def markedProbability (rates : Rates) (retained : Prefix) (mark : Mark)
    (t : ℝ) (k : ℕ) : ℝ :=
  match mark with
  | .immortal =>
    if k = 0 then 0 else minimalKernel rates retained true t 0 (k - 1) false false
  | .survives => minimalKernel rates retained false t 1 k true true
  | .dead => minimalKernel rates retained false t 1 k true false

noncomputable def familyFlow (rates : Rates) (retained : Prefix) (t : ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ,
    ((markedProbability rates retained .survives t k + markedProbability rates retained .dead t k : ℝ) : ℂ) *
      z ^ k

noncomputable def immigration (rates : Rates) (retained : Prefix) (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (∫ s in (0 : ℝ)..t, immigrationField rates retained (familyFlow rates retained s z))

noncomputable def markedPGF (rates : Rates) (retained : Prefix) (mark : Mark)
    (t : ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (markedProbability rates retained mark t k : ℂ) * z ^ k

noncomputable def wordLengthKernel (rates : Rates) (t : ℝ) (n k : ℕ) : ℝ :=
  minimalKernel rates none true t n k false false

def conservative (rates : Rates) : Prop :=
  ∀ n t, 0 ≤ t → HasSum (wordLengthKernel rates t n) 1

noncomputable def realBirth (rates : Rates) (z : ℝ) : ℝ :=
  ∑' j : ℕ, rates.birth j * z ^ (j + 1)

noncomputable def realBranch (rates : Rates) (z : ℝ) : ℝ :=
  rates.death * (1 - z) + z * (realBirth rates z - rates.total)

def stationary (rates : Rates) (p : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ p n) ∧ HasSum p 1 ∧
    ∀ t k, 0 ≤ t → HasSum (fun n => p n * wordLengthKernel rates t n k) (p k)

noncomputable def diskRadius (rates : Rates) (t rho : ℝ) : ℝ :=
  1 - (1 - rho) * Real.exp (-(rates.death + rates.total) * t)

noncomputable def prefixError (rates : Rates) (t rho : ℝ) (J : ℕ) : ℝ :=
  let R := diskRadius rates t rho
  let D := rates.total / (1 - R)
  let L := rates.death + 2 * rates.total + D
  let E := t * rates.total * R ^ (J + 2) * Real.exp (L * t)
  E + t * (D * E + rates.total * R ^ (J + 1))

noncomputable def samplePoint (rho : ℝ) (M i : ℕ) : ℂ :=
  rho * Complex.exp (2 * Real.pi * Complex.I * i / M)

noncomputable def fourierCoefficient (rho : ℝ) (M k : ℕ) (samples : ℕ → ℂ) : ℂ :=
  ((rho : ℂ) ^ k * M)⁻¹ *
    ∑ i ∈ Finset.range M, samples i * Complex.exp (-2 * Real.pi * Complex.I * k * i / M)

end ArbitraryBirth
