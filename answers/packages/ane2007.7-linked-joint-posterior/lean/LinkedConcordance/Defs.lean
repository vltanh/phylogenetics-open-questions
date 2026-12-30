module

public import Mathlib

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace LinkedConcordance

abbrev Samples (n : ℕ) := Fin n
abbrev Loci (m : ℕ) := Fin m
abbrev Clades (n : ℕ) (m : ℕ) := Loci m → Finset (Finset (Samples n))

structure Chromosome (n m p : ℕ) where
  population : Fin p
  descendants : Loci m → Finset (Samples n)
  deriving DecidableEq, Fintype

structure State (n m p : ℕ) where
  chromosomes : Finset (Chromosome n m p)
  recorded : Clades n m
  deriving DecidableEq, Fintype

def State.Valid {n m p : ℕ} (state : State n m p) : Prop :=
  (∀ b ∈ state.chromosomes, ∃ l, (b.descendants l).Nonempty) ∧
  (∀ l i, ∃! b, b ∈ state.chromosomes ∧ i ∈ b.descendants l)

abbrev Sign := Bool

def sign (b : Sign) : ℝ := if b then -1 else 1

abbrev Pattern (n k : ℕ) := Fin k → Samples n → Sign
abbrev Mask (n k : ℕ) := Fin k → Finset (Samples n)

def evenMask {n k : ℕ} (a : Mask n k) : Prop :=
  ∀ j, (a j).card % 2 = 0

instance {n k : ℕ} (a : Mask n k) : Decidable (evenMask a) :=
  inferInstanceAs (Decidable (∀ j, (a j).card % 2 = 0))

def character {n k : ℕ} (a : Mask n k) (y : Pattern n k) : ℝ :=
  ∏ j, ∏ i ∈ a j, sign (y j i)

def killRate {n m p k : ℕ} (locus : Fin k → Loci m) (rate : Fin k → ℝ)
    (a : Mask n k) (state : State n m p) : ℝ :=
  2 * ∑ j, rate j * ∑ b ∈ state.chromosomes,
    if (b.descendants (locus j) ∩ a j).card % 2 = 1 then 1 else 0

def coefficient {n k : ℕ} {H : Type*}
    (joint : Pattern n k → H → ℝ) (a : Mask n k) (h : H) : ℝ :=
  ∑ y, joint y h * character a y

def inversion {n k : ℕ} {H : Type*}
    (fourier : Mask n k → H → ℝ) (y : Pattern n k) (h : H) : ℝ :=
  ((2 : ℝ) ^ (n * k))⁻¹ * ∑ a, if evenMask a then character a y * fourier a h else 0

def posteriorWeight {S H : Type*} [Fintype S] [Fintype H]
    (prior : S → ℝ) (joint : S → H → ℝ) (s : S) (h : H) : ℝ :=
  (prior s * joint s h) / ∑ s', ∑ h', prior s' * joint s' h'

def substochastic {U : Type*} [Fintype U] (p : Matrix U U ℝ) : Prop :=
  (∀ i j, 0 ≤ p i j) ∧ ∀ i, ∑ j, p i j ≤ 1

noncomputable def poissonTerm (x : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-x) * x ^ j / Nat.factorial j

noncomputable def epochEntry {U : Type*} [Fintype U] [DecidableEq U]
    (b : Matrix U U ℝ) (t : ℝ) (i j : U) : ℝ :=
  ∑' a : ℕ, t ^ a / Nat.factorial a * (b ^ a) i j

noncomputable def truncatedEntry {U : Type*} [Fintype U] [DecidableEq U]
    (p : Matrix U U ℝ) (x : ℝ) (bound : ℕ) (i j : U) : ℝ :=
  ∑ a ∈ Finset.range (bound + 1), poissonTerm x a * (p ^ a) i j

noncomputable def clockMoment (c nu d : ℝ) : ℝ :=
  Real.exp (-4 * nu * d) * c / (c + 4 * nu)

end LinkedConcordance
