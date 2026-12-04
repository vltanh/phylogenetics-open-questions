import FragmentMixture.Defs

open scoped BigOperators

namespace FragmentMixture

/-- Theorem 1, the original fast fragment boundary probabilities. -/
theorem tkf_boundary_rows (birth death time : ℝ) (hb : 0 < birth)
    (hd : birth < death) (ht : 0 < time) (a : Kind) :
    (∀ b, 0 ≤ tkfBoundary birth death time a b) ∧
    (∑ b, tkfBoundary birth death time a b) = 1 := by
  sorry

/-- Theorem 1, correctly length-biased stationarity of the column chain. -/
theorem stationary_lift {K : ℕ} (p : Parameters K) (valid : p.Valid) :
    (∀ s, ∑ t, transition p s t = 1) ∧ (∑ s, stationary p s) = 1 ∧
    (∀ t, ∑ s, stationary p s * transition p s t = stationary p t) := by
  sorry

/-- Theorem 2, compressed forward recurrence equals the direct likelihood. -/
theorem compressed_likelihood {K : ℕ} (p : Parameters K) (emit : Emissions) (x : Coord) :
    likelihood p emit true x = likelihood p emit false x := by
  sorry

/-- Theorem 2, sufficient statistics aggregate through the same subtype factorization. -/
theorem compressed_boundary_count {K : ℕ} (p : Parameters K)
    (forwardAt future : State K → ℝ) (a b : Kind) :
    denseBoundaryCount p forwardAt future a b = compressedBoundaryCount p forwardAt future a b := by
  sorry

/-- Jensen's inequality for the finite same-support complete-data update. -/
theorem gem_monotone {T : Type} [Fintype T] (old new : T → ℝ)
    (old_pos : ∀ x, 0 < old x) (new_pos : ∀ x, 0 < new x)
    (gain : 0 ≤ expectedGain old new) : (∑ x, old x) ≤ ∑ x, new x := by
  sorry

/-- Theorem 3, positive quadrature of the length-biased beta mixing law. -/
theorem beta_quadrature (alpha gamma : ℝ) (ha : 0 < alpha) (hg : 1 < gamma)
    (K : ℕ) (hk : 0 < K) :
    ∃ node weight : Fin K → ℝ,
      (∀ j, 0 < node j ∧ node j < 1 ∧ 0 < weight j) ∧
      (∀ j : ℕ, j < 2 * K → mixtureMoment node weight j = betaBiasedMoment alpha gamma j) := by
  sorry

/-- Theorem 3, the discrete fresh-fragment law has the same length-biased weights. -/
theorem quadrature_reweighting {K : ℕ} (node weight : Fin K → ℝ)
    (positive : ∀ j, 0 ≤ node j ∧ node j < 1) (normalized : ∑ j, weight j = 1)
    (bias : ℝ) (hb : 0 < bias) (first : bias = ∑ j, weight j * (1 - node j)) :
    (∑ j, freshWeights node weight bias j) = 1 ∧
    (∀ j, freshWeights node weight bias j / (1 - node j) = weight j / bias) := by
  sorry

/-- Theorem 3, finite-window likelihood factors are preserved, including censoring. -/
theorem matched_window {K : ℕ} (node weight : Fin K → ℝ) (moment : ℕ → ℝ)
    (bias : ℝ) (H : ℕ) (matched : ∀ j ≤ H, mixtureMoment node weight j = moment j)
    (runs : List Run) (allowed : ∀ run ∈ runs, run.earlierLetters + run.edge.degree ≤ H) :
    (runs.map (runTerm node weight bias)).prod = (runs.map (momentRun moment bias)).prod := by
  sorry

end FragmentMixture
