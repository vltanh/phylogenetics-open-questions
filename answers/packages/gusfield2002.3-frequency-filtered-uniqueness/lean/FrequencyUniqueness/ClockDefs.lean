module

public import FrequencyUniqueness.EpochDefs
public import FrequencyUniqueness.SamplingDefs

@[expose] public section
noncomputable section
namespace FrequencyUniqueness
open Finset MeasureTheory
attribute [local instance] Classical.propDecidable

def epochProbability (θ r : ℝ) (j : ℕ) : ℝ :=
  ∫ x : ℝ in Set.Ioi 0, r * Real.exp (-(r*x)) * (Real.exp (-(θ*x)) * (θ*x)^j / j.factorial)

def likelihood {N : ℕ} (θ : ℝ) (m : ℕ) (z : Counts N) : ℝ :=
  epochProbability θ 1 (m - loadSites z) * ∏ i, epochProbability θ (i.val+2) (z i)

def normalizer (θ : ℝ) (N m : ℕ) : ℝ :=
  (1 / (1 + θ)) * (θ / (1 + θ))^m * ∏ i : Fin N, ((i.val:ℝ)+2) / (θ+i.val+2)

def poissonFailure {n m : ℕ} (θ : ℝ) (P : Counts (2*n-2) → Matrix n m → ℝ) : ℝ :=
  (∑ z ∈ box (2*n-2) m, likelihood θ m z * ambiguity (P z)) /
  (∑ z ∈ box (2*n-2) m, likelihood θ m z)

/-- Probabilities for the projected merger history of a fixed copy and its partner. -/
def EpochTrace {n m : ℕ} (k : ℕ) (P : Matrix n m → ℝ) : Prop :=
  ∃ (c d : Fin m) (u v : Fin n → ℕ → ℝ),
    c ≠ d ∧ (∀ i, u i (2*n) = 1) ∧
    (∀ i j, k ≤ j → j < 2*n → u i j = u i (j+1) * (1 - 2 / ((j:ℝ)+1))) ∧
    (∀ i, v i k = u i k * (1/k)) ∧
    (∀ i j, 2 ≤ j → j < k → v i j = v i (j+1) * (1 - 2 / (((j:ℝ)+1)*j))) ∧
    ∀ i, (∑ H, if witness H i c d then P H else 0) = v i 2

/-- The input clock for i+2 lineages lasts until their next merger. -/
structure KingmanClocks {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T : Ω → Lengths n) (clock : Fin (2*n-1) → Ω → ℝ) : Prop where
  tree : ∀ ω, RootedLengths (T ω)
  measurable : ∀ A, Measurable (fun ω => T ω A)
  lengths : ∀ ω, treeLength (T ω) = ∑ i, ((i.val:ℝ)+2) * clock i ω
  finite : ∀ i, Integrable (clock i) μ
  mean : ∀ i, (∫ ω, clock i ω ∂μ) = 2 / (((i.val:ℝ)+2)*(i.val+1))
  consistency : ∀ x y : Copy n, x ≠ y → ∀ u : ℝ, 0 < u →
    (∫ ω, short (delay (T ω) x y) u ∂μ) = 1 - Real.exp (-u)

end FrequencyUniqueness
