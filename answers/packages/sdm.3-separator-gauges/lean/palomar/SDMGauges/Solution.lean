import SDMGauges.Main

namespace SDMGaugesChallenge

open SDMGauges
open scoped BigOperators
variable {r : ℕ}

-- Lemma 1: positive weighted variance
theorem weighted_variance_zero_iff {α : Type*} [Fintype α]
    (w z : α → ℝ) (hw : ∀ i, 0 < w i) (hW : (∑ i, w i) ≠ 0) :
    weightedVariance w z = 0 ↔ ∀ i j, z i = z j := by
  exact SDMGauges.weighted_variance_zero_iff w z hw hW

-- Theorem 2: arbitrary-data residual invariance
theorem raw_residual_invariant {r : ℕ} (hub spoke : CoreData r)
    (xy : Fin r → ℝ) (s : Parameters r) (t : Fin r → ℝ) (e : Comparison r) :
    rawResidual hub spoke xy (shift s t) e = rawResidual hub spoke xy s e := by
  exact SDMGauges.raw_residual_invariant hub spoke xy s t e

-- Theorem 2: arbitrary-data score invariance
theorem raw_score_invariant {r : ℕ} (w : Comparison r → ℝ)
    (hub spoke : CoreData r) (xy : Fin r → ℝ)
    (s : Parameters r) (t : Fin r → ℝ) :
    rawScore w hub spoke xy (shift s t) = rawScore w hub spoke xy s := by
  exact SDMGauges.raw_score_invariant w hub spoke xy s t

-- Theorem 2: normalized gauge translations
theorem shift_preserves_normalization {r : ℕ} (s : Parameters r)
    (t : Fin r → ℝ) (hn : Normalized s) (ht : (∑ p, t p) = 0) :
    Normalized (shift s t) := by
  exact SDMGauges.shift_preserves_normalization s t hn ht

-- Theorem 2: distinct parameter vectors
theorem shift_nontrivial {r : ℕ} (s : Parameters r) (t : Fin r → ℝ)
    (ht : t ≠ fun _ => 0) : shift s t ≠ s := by
  exact SDMGauges.shift_nontrivial s t ht

-- Theorem 3: complete exact-fit characterization
theorem full_kernel {D : CoreData r} {dxy : ℝ} {θ : Rates r}
    (hθ : PositiveRates θ) (hD : ResolvedCores D) (s : Parameters r) :
    (Normalized s ∧ Agreement D dxy θ s) ↔ GaugeForm θ s := by
  exact SDMGauges.full_kernel hθ hD s

-- Theorem 3: all positive comparison weights
theorem weighted_minimizers {D : CoreData r} {dxy : ℝ} {θ : Rates r}
    (hθ : PositiveRates θ) (hD : ResolvedCores D)
    (w : Comparison r → ℝ) (hw : ∀ e, 0 < w e) (s : Parameters r) :
    (Normalized s ∧ score w D dxy θ s = 0) ↔ GaugeForm θ s := by
  exact SDMGauges.weighted_minimizers hθ hD w hw s

-- Theorem 3: positive effective scale
theorem scale_pos (θ : Rates r) (hθ : PositiveRates θ) : 0 < scale θ := by
  exact SDMGauges.scale_pos θ hθ

-- Corollary 4: unique free coordinates
theorem free_coordinate_parameterization {m : ℕ} {D : CoreData (m + 1)}
    {dxy : ℝ} {θ : Rates (m + 1)} (hθ : PositiveRates θ)
    (hD : ResolvedCores D) (s : Parameters (m + 1)) :
    (Normalized s ∧ Agreement D dxy θ s) ↔
      ∃! u : Fin m → ℝ, s = gauge θ (balanced u) := by
  exact SDMGauges.free_coordinate_parameterization hθ hD s

-- Proposition 5: overlap count expression
theorem overlap_count_slack (r : ℝ) :
    (6 * r + (r - 1)) + (4 * r + 2) - (4 * r + 6 * r) = r + 1 := by
  exact SDMGauges.overlap_count_slack r

-- Coverage definition: every pair is observed
theorem complete_pair_coverage {r : ℕ} (hr : 0 < r) (a b : Taxon r) :
    ∃ g : Gene r, inPanel g a ∧ inPanel g b := by
  exact SDMGauges.complete_pair_coverage hr a b

-- Proposition 6: full binary tree leaf count
theorem tree_leaf_count (r : ℕ) : (treeShape r).leafCount = 4 * r + 2 := by
  exact SDMGauges.tree_leaf_count r

-- Proposition 6: labelled leaves belong to the tree
theorem labelled_paths_are_leaves {r : ℕ} (x : Taxon r) :
    leafPath x ∈ (treeShape r).words := by
  exact SDMGauges.labelled_paths_are_leaves x

-- Proposition 6: every leaf receives a label
theorem every_leaf_is_labelled (r : ℕ) (w : List Bool) (hw : w ∈ (treeShape r).words) :
    ∃ x : Taxon r, leafPath x = w := by
  exact SDMGauges.every_leaf_is_labelled r w hw

-- Proposition 6: distinct taxa receive distinct leaves
theorem leafPath_injective (r : ℕ) : Function.Injective (@leafPath r) := by
  exact SDMGauges.leafPath_injective r

-- Proposition 6: resolved genuine core quartets
theorem tree_cores_resolved (r : ℕ) : ResolvedCores (treeCore r) := by
  exact SDMGauges.tree_cores_resolved r

-- Proposition 6: exact path-distance sums
theorem tree_cherry_sums {r : ℕ} (p q : Fin r) (hpq : p < q) :
    fourSums (@treeDistance r) p q =
      ((q.val : ℝ) - p.val + 8,
       2 * (r : ℝ) - p.val - q.val + 8,
       2 * (r : ℝ) - p.val - q.val + 8) := by
  exact SDMGauges.tree_cherry_sums p q hpq

-- Proposition 6: source deformation equals output
theorem deformed_gauge_output {r : ℕ} (D : Taxon r → Taxon r → ℝ)
    (θ : Rates r) (hθ : PositiveRates θ) (t : Fin r → ℝ)
    (g : Gene r) (a b : Taxon r) (ha : inPanel g a) (hb : inPanel g b)
    (hab : a ≠ b) :
    deformed D θ (gauge θ t) g a b = perturbed D (scale θ) t a b := by
  exact SDMGauges.deformed_gauge_output D θ hθ t g a b ha hb hab

-- Proposition 6: averaging the common pair value
theorem weighted_mean_constant {α : Type*} [Fintype α]
    (w z : α → ℝ) (c : ℝ) (hW : (∑ i, w i) ≠ 0)
    (hz : ∀ i, z i = c) : weightedMean w z = c := by
  exact SDMGauges.weighted_mean_constant w z c hW hz

-- Theorem 7: every nonzero gauge is nonadditive
theorem every_nonzero_gauge_violates_four_point {r : ℕ} (c : ℝ) (hc : 0 < c)
    (t : Fin r → ℝ) (ht : (∑ p, t p) = 0) (hn : t ≠ fun _ => 0) :
    ∃ p q, p < q ∧
      let S := fourSums (perturbed (@treeDistance r) c t) p q
      ¬ FourPoint S.1 S.2.1 S.2.2 := by
  exact SDMGauges.every_nonzero_gauge_violates_four_point c hc t ht hn

-- Remark after Theorem 7: positive deformed pendant edges
theorem positive_pendant_lengths (c t : ℝ) (h : |t| < c) :
    0 < c + t ∧ 0 < c - t := by
  exact SDMGauges.positive_pendant_lengths c t h

-- Proposition 8: arbitrarily small metric ambiguities
theorem small_perturbations_are_metrics («λ» : ℚ) (hweight : 0 < «λ») (hweight1 : «λ» ≤ 1) :
    MetricMatrix (rationalOutput («λ» / 2)) := by
  exact SDMGauges.small_perturbations_are_metrics «λ» hweight hweight1

-- Proposition 8: exact four-point sums
theorem rational_witness_sums (ε : ℚ) :
    rationalOutput ε (Sum.inr 0) (Sum.inr 1) +
      rationalOutput ε (Sum.inl (0, 0)) (Sum.inl (1, 0)) = 9 ∧
    rationalOutput ε (Sum.inr 0) (Sum.inl (0, 0)) +
      rationalOutput ε (Sum.inr 1) (Sum.inl (1, 0)) = 11 + 2 * ε ∧
    rationalOutput ε (Sum.inr 0) (Sum.inl (1, 0)) +
      rationalOutput ε (Sum.inr 1) (Sum.inl (0, 0)) = 11 - 2 * ε := by
  exact SDMGauges.rational_witness_sums ε

-- Theorem 9: unique anchored fit
theorem anchors_fix_kernel {m : ℕ} {D : CoreData (m + 1)}
    {dxy : ℝ} {θ : Rates (m + 1)} (hθ : PositiveRates θ)
    (hD : ResolvedCores D) (s : Parameters (m + 1)) :
    (Normalized s ∧ Agreement D dxy θ s ∧ Anchored s) ↔
      s = gauge θ (fun _ => 0) := by
  exact SDMGauges.anchors_fix_kernel hθ hD s

-- Theorem 9: irredundant anchor constraints
theorem anchors_irredundant {m : ℕ} (θ : Rates (m + 1))
    (hθ : PositiveRates θ) (D : CoreData (m + 1)) (dxy : ℝ)
    (i : Fin m) (z : ℝ) (hz : z ≠ 0) :
    ∃ s : Parameters (m + 1), Normalized s ∧ Agreement D dxy θ s ∧
      (∀ j : Fin m, j ≠ i → s.xOffset j.succ = s.yOffset j.succ) ∧
      s.xOffset i.succ ≠ s.yOffset i.succ := by
  exact SDMGauges.anchors_irredundant θ hθ D dxy i z hz

-- Proposition 10: observed quartet contrast ratio
theorem quartet_ratio (a b κ : ℝ) (hb : b ≠ 0) (hκ : κ ≠ 0) :
    (a * κ) / (b * κ) = a / b := by
  exact SDMGauges.quartet_ratio a b κ hb hκ

-- Proposition 10: normalized calibration formula
theorem ratio_calibration {r : ℕ} (θ : Rates r) (hθ : PositiveRates θ) :
    ((r : ℝ) + 1) / (1 + ∑ p, θ.hub / θ.spoke p) = scale θ / θ.hub := by
  exact SDMGauges.ratio_calibration θ hθ

-- Theorem 3: actual global-minimizer characterization
theorem global_minimizers {D : CoreData r} {dxy : ℝ} {θ : Rates r}
    (hθ : PositiveRates θ) (hD : ResolvedCores D)
    (w : Comparison r → ℝ) (hw : ∀ e, 0 < w e) (s : Parameters r) :
    (Normalized s ∧ ∀ v : Parameters r, Normalized v →
      score w D dxy θ s ≤ score w D dxy θ v) ↔ GaugeForm θ s := by
  exact SDMGauges.global_minimizers hθ hD w hw s

-- Theorem 2: each actual repeated satellite value is unchanged
theorem raw_satellite_value_invariant {r : ℕ} (xy : Fin r → ℝ)
    (s : Parameters r) (t : Fin r → ℝ) (p : Fin r) :
    rawSatelliteValue xy (shift s t) p = rawSatelliteValue xy s p := by
  exact SDMGauges.raw_satellite_value_invariant xy s t p

-- Theorem 2: literal original weighted-variance objective invariance
theorem original_score_invariant {r : ℕ} (wHub : ℝ) (wSpoke : Fin r → ℝ)
    (hub spoke : CoreData r) (xy : Fin r → ℝ)
    (s : Parameters r) (t : Fin r → ℝ) :
    originalScore wHub wSpoke hub spoke xy (shift s t) =
      originalScore wHub wSpoke hub spoke xy s := by
  exact SDMGauges.original_score_invariant wHub wSpoke hub spoke xy s t

end SDMGaugesChallenge
