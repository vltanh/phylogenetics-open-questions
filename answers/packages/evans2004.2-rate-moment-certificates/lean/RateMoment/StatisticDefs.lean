module

public import RateMoment.LawDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace RateMoment

open MeasureTheory Set Filter Topology


/-- Finite or unrestricted support, optionally with mean one and a second-moment cap. -/
def lawClass (d : ℕ) (fin : Bool) (cap : Option ℝ) : Set (Measure ℝ) :=
  {μ | admissible d μ ∧
    (fin = true → ∃ s : Set ℝ, s.Finite ∧ ∀ᵐ x ∂μ, x ∈ s) ∧
    ∀ M : ℝ, cap = some M → admissible 2 μ ∧ lawMoment μ 1 = 1 ∧ lawMoment μ 2 ≤ M}

/-- A convex mixture when the right-hand weight belongs to the unit interval. -/
def lawMix (μ ν : Measure ℝ) (t : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1-t) • μ + ENNReal.ofReal t • ν

/-- The observed powers and the fixed sister-pair contrast. -/
def lawSummary (d : ℕ) (μ : Measure ℝ) : (Fin (d+1) → ℝ) × ℝ :=
  (fun k => lawMoment μ k.val, lawLaplace μ 4)

/-- The indicator that every site has the same rate. -/
def constantRate (μ : Measure ℝ) : ℝ :=
  if ∃ a : ℝ, 0 < a ∧ μ = Measure.dirac a then 1 else 0

variable {Y : Type*}

/-- Right continuity at the start of every segment of mixtures. -/
def mixtureContinuous [TopologicalSpace Y] (C : Set (Measure ℝ)) (H : Measure ℝ → Y) : Prop :=
  ∀ μ ∈ C, ∀ ν ∈ C, Tendsto (fun t => H (lawMix μ ν t)) (𝓝[>] 0) (𝓝 (H μ))

/-- Law statistics that are constant under every observational equivalence. -/
def statisticIdentified (d : ℕ) (C : Set (Measure ℝ)) (H : Measure ℝ → Y) : Prop :=
  ∀ μ ∈ C, ∀ ν ∈ C, ∀ u t : ℝ, 2 < u → 2 < t →
    (∀ k ≤ d, lawMoment μ k = lawMoment ν k) →
    lawTripod μ u = lawTripod ν t → H μ = H ν

/-- Edge statistics evaluated at the exponent argument u = 2(1 + σ). -/
def edgeIdentified (d : ℕ) (C : Set (Measure ℝ)) (h : ℝ → Y) : Prop :=
  ∀ μ ∈ C, ∀ ν ∈ C, ∀ u t : ℝ, 2 < u → 2 < t →
    (∀ k ≤ d, lawMoment μ k = lawMoment ν k) →
    lawTripod μ u = lawTripod ν t → h u = h t

/-- Constancy on either side leaves the value at four unrestricted. -/
def edgeClasses (h : ℝ → Y) : Prop :=
  (∀ u ∈ Ioo (2 : ℝ) 4, h u = h 3) ∧ (∀ u ∈ Ioi (4 : ℝ), h u = h 6)

end RateMoment
