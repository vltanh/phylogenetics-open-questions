module

public import GapEvents.Main

@[expose] public section

open scoped BigOperators

namespace GapEventsChallenge

open GapEvents

/-- Theorem 1: one common mask factor and independent residue marginals. -/
theorem one_mask_factor {X : Type} [Fintype X] (mask : ℝ) (site : X → ℝ)
    {k : ℕ} («matches» : Fin k → X → Prop) :
    blockMass mask site «matches» = mask * (∏ j, residueMass site «matches» j) ∧
      columnProduct mask site «matches» = mask^k * (∏ j, residueMass site «matches» j) := by
  exact GapEvents.one_mask_factor mask site «matches»

/-- Theorem 2: the suffix recurrence sums all compatible segmentations. -/
theorem latent_boundaries {M : Type} (maskMass : M → ℝ) (duration : ℕ → ℝ)
    (masks : List M) (b : ℕ) :
    durationDP maskMass duration b masks = exactDurationMass maskMass duration masks b := by
  exact GapEvents.latent_boundaries maskMass duration masks b

/-- Theorem 3: the minimum pair score reveals ascertainment and the scores give depths. -/
theorem log_depths {n v : ℕ} (hn : 3 ≤ n) (T : LossTree n v) :
    0 < visible T ∧ (∀ i j, 0 < presence T i j) ∧
    (∀ i, -Real.log (presence T i i) - Real.log (visible T) = leafDepth T i) ∧
    (∀ i j, i ≠ j →
      depthScore (presence T) i j = mrcaDepth T i j + Real.log (visible T)) ∧
    (∀ i j, i ≠ j → Real.log (visible T) ≤ depthScore (presence T) i j) ∧
    (∃ i j, i ≠ j ∧ Real.log (visible T) = depthScore (presence T) i j) := by
  exact GapEvents.log_depths hn T

/-- Theorem 3: weighted concentration protects every rooted triplet. -/
theorem weighted_triplet_bound {n v b : ℕ} (hn : 3 ≤ n) (hb : 0 < b)
    (T : LossTree n v) (size : Fin b → ℕ) (hs : ∀ k, 0 < size k)
    (f a : ℝ) (hf : 0 < f) (ha : 0 < a)
    (minEdge : ∀ u, u ≠ 0 → f ≤ T.length u)
    (minMass : ∀ i j, a ≤ presence T i j) :
    failureMass T size ≤ 2 * ((n + n.choose 2 : ℕ) : ℝ) *
      Real.exp (-2 * effectiveBlocks size * (safeTolerance a f)^2) := by
  exact GapEvents.weighted_triplet_bound hn hb T size hs f a hf ha minEdge minMass

/-- Theorem 3: the observed number of columns bounds the effective sample size. -/
theorem effective_blocks_lower {b : ℕ} (hb : 0 < b) (size : Fin b → ℕ)
    (cap : ℕ) (hc : 0 < cap) (bounds : ∀ k, 0 < size k ∧ size k ≤ cap) :
    (∑ k, (size k : ℝ)) / (cap : ℝ) ≤ effectiveBlocks size := by
  exact GapEvents.effective_blocks_lower hb size cap hc bounds

/-- Theorem 4: fixed JC69 candidates reverse their inferred topology. -/
theorem quartet_odds :
    observedOdds 0 = 95 / 28 ∧
    observedOdds 1 = 19 / 28 ∧ observedOdds 2 = 19 / 140 := by
  exact GapEvents.quartet_odds

/-- Theorem 4: exact risk increase in the masks-only experiment. -/
theorem mask_bayes_regret :
    maskError true - maskError false = 20 / 19773 := by
  exact GapEvents.mask_bayes_regret

end GapEventsChallenge
