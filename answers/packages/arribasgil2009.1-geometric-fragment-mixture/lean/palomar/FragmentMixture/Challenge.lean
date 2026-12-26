module

public import FragmentMixture.Defs

public section

set_option warningAsError false

open scoped BigOperators

namespace FragmentMixture

theorem tkf_boundary_rows (birth death time : ℝ) (hb : 0 < birth)
    (hd : birth < death) (ht : 0 < time) (a : Kind) :
    (∀ b, 0 ≤ tkfBoundary birth death time a b) ∧
    (∑ b, tkfBoundary birth death time a b) = 1 := by
  sorry

theorem stationary_lift {K : ℕ} (p : Parameters K) (valid : p.Valid) :
    (∀ s, ∑ t, transition p s t = 1) ∧ (∑ s, stationary p s) = 1 ∧
    (∀ t, ∑ s, stationary p s * transition p s t = stationary p t) := by
  sorry

theorem compressed_likelihood {K : ℕ} (p : Parameters K) (emit : Emissions) (x : Coord) :
    likelihood p emit true x = likelihood p emit false x := by
  sorry

theorem compressed_boundary_count {K : ℕ} (p : Parameters K)
    (forwardAt future : State K → ℝ) (a b : Kind) :
    denseBoundaryCount p forwardAt future a b = compressedBoundaryCount p forwardAt future a b := by
  sorry

theorem gem_monotone {T : Type} [Fintype T] (old new : T → ℝ)
    (old_pos : ∀ x, 0 < old x) (new_pos : ∀ x, 0 < new x)
    (gain : 0 ≤ expectedGain old new) : (∑ x, old x) ≤ ∑ x, new x := by
  sorry

theorem beta_quadrature_one (alpha gamma : ℝ) (ha : 0 < alpha) (hg : 1 < gamma) :
    ∃ node weight : Fin 1 → ℝ,
      (∀ j, 0 < node j ∧ node j < 1 ∧ 0 < weight j) ∧
      (∀ j : ℕ, j < 2 → mixtureMoment node weight j = betaBiasedMoment alpha gamma j) := by
  sorry

theorem beta12_quadrature_two :
    ∃ node weight : Fin 2 → ℝ,
      (∀ j, 0 < node j ∧ node j < 1 ∧ 0 < weight j) ∧
      (∀ j : ℕ, j < 4 → mixtureMoment node weight j = betaBiasedMoment 1 2 j) := by
  sorry

theorem quadrature_reweighting {K : ℕ} (node weight : Fin K → ℝ)
    (positive : ∀ j, 0 ≤ node j ∧ node j < 1) (_normalized : ∑ j, weight j = 1)
    (bias : ℝ) (hb : 0 < bias) (first : bias = ∑ j, weight j * (1 - node j)) :
    (∑ j, freshWeights node weight bias j) = 1 ∧
    (∀ j, freshWeights node weight bias j / (1 - node j) = weight j / bias) := by
  sorry

theorem matched_window {K : ℕ} (node weight : Fin K → ℝ) (moment : ℕ → ℝ)
    (bias : ℝ) (H : ℕ) (matched : ∀ j ≤ H, mixtureMoment node weight j = moment j)
    (runs : List Run) (allowed : ∀ run ∈ runs, run.earlierLetters + run.edge.degree ≤ H) :
    (runs.map (runTerm node weight bias)).prod = (runs.map (momentRun moment bias)).prod := by
  sorry

theorem compound_geometric_gap (b r z : ℝ) (hb : b < 1) (hr : r < 1)
    (hz0 : 0 ≤ z) (hz : z < 1) :
    let f := (1-r)*z/(1-r*z)
    (1-b)*f/(1-b*f) = (1-(b+r-b*r))*z/(1-(b+r-b*r)*z) := by
  sorry

end FragmentMixture
