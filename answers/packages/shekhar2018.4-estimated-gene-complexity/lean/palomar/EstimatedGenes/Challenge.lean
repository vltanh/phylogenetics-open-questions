import Mathlib

/-! Conditional/core statements only; see THEOREM-MAP.md. Deliberate Challenge holes. -/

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

namespace EstimatedGenesChallenge

open EstimatedGenes Finset

theorem clock_envelope (H : ℝ) (E t : ℕ → ℝ) (m : ℕ)
    (hH : 0 ≤ H) (ht0 : t 0 = 0)
    (hE : ∀ i < m, 0 ≤ E i)
    (hstep : ∀ i < m, t (i + 1) ≤ max (t i) H + E i) :
    ∀ k ≤ m, t k ≤ clockEnvelope H E k := by
  sorry

theorem event_span_lower (t E : ℕ → ℝ) (a b : ℕ) (e : ℝ)
    (hab : a < b) (hE : ∀ i, 0 ≤ E i)
    (hmin : ∀ i, e ≤ E i) (hstep : ∀ i, E i ≤ t (i + 1) - t i) :
    e ≤ t b - t a := by
  sorry

theorem clipped_product_lower (u x : ℝ) (hu : 0 ≤ u) (hx : 0 ≤ x) :
    min u 1 * min x 1 ≤ min (u * x) 1 := by
  sorry

theorem clipped_clock_event_split (s t y : ℝ) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (h : clippedClock s t ≤ y) :
    t ≤ Real.exp s * y ∨ (1 < t ∧ Real.exp (-s * t) ≤ y) := by
  sorry

theorem exponential_clipped_smallball {Ω : Type*} (P : EventProbability Ω)
    (E : Ω → ℝ) (rate s α : ℝ) (hExp : ExponentialMarginal P E rate)
    (hs : 0 < s) (hα : 0 < α) (hα1 : α ≤ 1) (hαs : α * s ≤ rate)
    (y : ℝ) (hy : 0 < y) :
    P.prob {ω | clippedClock s (E ω) ≤ y} ≤
      (rate * Real.exp s + 1) * y ^ α := by
  sorry

theorem joint_clock_smallball {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    (P : EventProbability Ω) (marginal : ι → EventProbability ℝ)
    (E : ι → Ω → ℝ) (rate : ι → ℝ) (H s α : ℝ)
    (hExp : ∀ i, ExponentialMarginal (marginal i) id (rate i))
    (hs : 0 < s) (hα : 0 < α) (hα1 : α ≤ 1)
    (hRate : ∀ i, α * s < rate i)
    (hTransfer : IndependentScaleTransfer P marginal E rate s α)
    (x : ℝ) (hx : 0 < x) :
    P.prob (smallClockEvent E H s x) ≤ smallBallConstant rate H s α * x ^ α := by
  sorry

theorem finite_laplace_bins (N : ℕ) (mass : ℕ → ℝ) (C α : ℝ)
    (hC : 0 ≤ C) (hα : α ≤ 1)
    (hmass : ∀ j < N, mass j ≤ C * ((j : ℝ) + 1) ^ α) :
    (∑ j ∈ range N, mass j * Real.exp (-((j : ℝ) ^ 2))) ≤ 3 * C := by
  sorry

theorem moment_product_telescope (N : ℕ) :
    (∏ j ∈ range N, (((j : ℝ) + 3) * ((j : ℝ) + 2)) /
      (((j : ℝ) + 1) * ((j : ℝ) + 4))) =
      3 * ((N : ℝ) + 1) / ((N : ℝ) + 3) := by
  sorry

theorem arbitrary_error_margin (M : Fin 3 → Fin 3 → ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (i j : Fin 3) (hij : i ≠ j) :
    trueMass M i - trueMass M j - 2 * errorMass M ≤
      estimatedMass M i - estimatedMass M j := by
  sorry

theorem one_way_error_sharp (p₀ p₁ p₂ η : ℝ) :
    errorMass (oneWayError p₀ p₁ p₂ η) = η ∧
    estimatedMass (oneWayError p₀ p₁ p₂ η) 0 -
      estimatedMass (oneWayError p₀ p₁ p₂ η) 1 = (p₀ - p₁) - 2 * η := by
  sorry

theorem one_way_error_nonnegative (p₀ p₁ p₂ η : ℝ)
    (hη : 0 ≤ η) (hηp : η ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) :
    ∀ i j, 0 ≤ oneWayError p₀ p₁ p₂ η i j := by
  sorry

theorem gene_budget (K Δ α L η : ℝ)
    (hK : 0 ≤ K) (hΔ : 0 < Δ) (hα : 0 < α) (hL : 0 < L)
    (hbudget : (4 * K / Δ) ^ (2 / α) ≤ L)
    (herror : η ≤ K / L ^ (α / 2)) :
    η ≤ Δ / 4 := by
  sorry

theorem estimated_margin_from_budget (Δ η margin : ℝ)
    (herror : η ≤ Δ / 4) (hmargin : Δ - 2 * η ≤ margin) :
    Δ / 2 ≤ margin := by
  sorry

theorem locus_budget (M δ m Δ error : ℝ) (hM : 0 < M) (hδ : 0 < δ)
    (hbudget : 8 * Real.log (M / δ) ≤ m * Δ ^ 2)
    (herror : error ≤ M * Real.exp (-(m * Δ ^ 2 / 8))) :
    error ≤ δ := by
  sorry

theorem cap_union (D y : ℝ) (hd : 1 ≤ Real.log D) :
    min 1 (D * Real.exp (-y)) ≤ Real.exp 1 * Real.exp (-y / Real.log D) := by
  sorry

theorem edge_clock_bound (s T R W d k : ℝ)
    (hs : 0 ≤ s) (hw : 0 ≤ W) (hk : 1 ≤ k)
    (hT : T ≤ R + W) (hd : W ≤ k * d) :
    clippedClock s W * Real.exp (-s * R) ≤
      k * (min d 1 * Real.exp (-s * T)) := by
  sorry

end EstimatedGenesChallenge
