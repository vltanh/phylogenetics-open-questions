import Mathlib

/-!
Definitions for the source-reviewed conditional formalization of the paper.
No stochastic phylogenetic model is postulated here. `EventProbability` records ordinary
finite-event probability laws, and `IndependentScaleTransfer` is the explicit Fubini/moment
interface needed to pass from exponential marginals to their independent product.
-/

-- BEGIN SHARED DEFINITIONS
noncomputable section

namespace EstimatedGenes

open Finset

structure EventProbability (Ω : Type*) where
  prob : Set Ω → ℝ
  empty : prob ∅ = 0
  univ : prob Set.univ = 1
  nonneg : ∀ A, 0 ≤ prob A
  mono : ∀ {A B}, A ⊆ B → prob A ≤ prob B
  union_le : ∀ A B, prob (A ∪ B) ≤ prob A + prob B

/-- Exact lower and upper tails of an exponential random variable.
Support is encoded by its tails, not an impossible pointwise positivity assertion on ℝ. -/
structure ExponentialMarginal {Ω : Type*} (P : EventProbability Ω)
    (E : Ω → ℝ) (rate : ℝ) : Prop where
  rate_pos : 0 < rate
  lower_tail : ∀ x, 0 ≤ x → P.prob {ω | E ω ≤ x} = 1 - Real.exp (-rate * x)
  upper_tail : ∀ x, 0 ≤ x → P.prob {ω | x ≤ E ω} = Real.exp (-rate * x)

def clippedClock (s t : ℝ) : ℝ := min t 1 * Real.exp (-s * t)

def clockEnvelope (H : ℝ) (E : ℕ → ℝ) (k : ℕ) : ℝ :=
  H + ∑ i ∈ Finset.range k, E i

def remainingClockSum {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → Ω → ℝ) (i : ι) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, E j ω

def otherMoment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rate : ι → ℝ) (u : ℝ) (i : ι) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, rate j / (rate j - u)

def smallBallConstant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rate : ι → ℝ) (H s α : ℝ) : ℝ :=
  Real.exp (α * s * H) *
    ∑ i, (rate i * Real.exp s + 1) * otherMoment rate (α * s) i

/-- Event that one clock makes the minimum-times-height proxy small. This is equivalent
to the event for the minimum over all clocks, without choosing an `inf'` witness. -/
def smallClockEvent {ι Ω : Type*} [Fintype ι]
    (E : ι → Ω → ℝ) (H s x : ℝ) : Set Ω :=
  {ω | ∃ i, min (E i ω) 1 * Real.exp (-s * (H + ∑ j, E j ω)) ≤ x}

/-- The explicitly external analytic interface: conditioning on the other independent
clocks turns a scalar power-tail bound into its exponential-moment multiple.
The manuscript derives this from Fubini and E(exp(u E_j)) = rate_j/(rate_j-u).
It is quantified over every scalar coefficient, not an assumed small-ball conclusion. -/
def IndependentScaleTransfer {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    (P : EventProbability Ω) (marginal : ι → EventProbability ℝ)
    (E : ι → Ω → ℝ) (rate : ι → ℝ) (s α : ℝ) : Prop :=
  ∀ i c, 0 ≤ c →
    (∀ y, 0 < y → (marginal i).prob {t | clippedClock s t ≤ y} ≤ c * y ^ α) →
    ∀ x, 0 < x →
      P.prob {ω | clippedClock s (E i ω) ≤
        x * Real.exp (s * remainingClockSum E i ω)} ≤
      c * x ^ α * otherMoment rate (α * s) i

def trueMass (M : Fin 3 → Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  M i 0 + M i 1 + M i 2

def estimatedMass (M : Fin 3 → Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  M 0 i + M 1 i + M 2 i

def errorMass (M : Fin 3 → Fin 3 → ℝ) : ℝ :=
  M 0 1 + M 0 2 + M 1 0 + M 1 2 + M 2 0 + M 2 1

def oneWayError (p₀ p₁ p₂ η : ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun i j => if i = 0 ∧ j = 0 then p₀ - η
    else if i = 0 ∧ j = 1 then η
    else if i = 1 ∧ j = 1 then p₁
    else if i = 2 ∧ j = 2 then p₂ else 0

end EstimatedGenes
-- END SHARED DEFINITIONS
