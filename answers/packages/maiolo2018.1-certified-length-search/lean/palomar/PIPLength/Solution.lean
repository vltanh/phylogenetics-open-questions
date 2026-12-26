import PIPLength.Main

namespace PIPLengthChallenge
open PIPLength
noncomputable section

/-- Lemma 2.1: finite JC pruning identity. -/
theorem jc_convolution (z₁ z₂ : ℝ) (a b : Fin 4) :
    (∑ r : Fin 4, (1 / 4 : ℝ) * jc z₁ r a * jc z₂ r b) =
      (1 / 4 : ℝ) * jc (z₁ * z₂) a b := by
  apply PIPLength.jc_convolution <;> assumption

/-- Lemma 2.1: paired intensities. -/
theorem root_pair_closed (ρ u v z₁ z₂ : ℝ) (a b : Fin 4) :
    rootPairIntensity ρ u v z₁ z₂ a b =
      if a = b then matchIntensity ρ (u * v) (z₁ * z₂)
      else mismatchIntensity ρ (u * v) (z₁ * z₂) := by
  apply PIPLength.root_pair_closed <;> assumption

/-- Lemma 2.1: singleton intensity. -/
theorem singleton_closed (ρ u v : ℝ) :
    singletonIntensity ρ u v = gapIntensity ρ (u * v) := by
  apply PIPLength.singleton_closed <;> assumption

/-- Lemma 2.1: total visible intensity. -/
theorem visible_intensity (ρ d z : ℝ) :
    4 * matchIntensity ρ d z + 12 * mismatchIntensity ρ d z +
      8 * gapIntensity ρ d = ρ * (2 - d) := by
  apply PIPLength.visible_intensity <;> assumption

/-- Lemma 2.2: positive finite-rate realization. -/
theorem positive_rate_realization (d z : ℝ)
    (hd₀ : 0 < d) (hd₁ : d < 1) (hz₀ : 0 < z) (hz₁ : z < 1) :
    ∃ t s : ℝ, 0 < t ∧ 0 < s ∧
      Real.exp (-t) * Real.exp (-t) = d ∧
      Real.exp (-(s * t)) * Real.exp (-(s * t)) = z := by
  apply PIPLength.positive_rate_realization <;> assumption

/-- Proposition 2.3: canonical parameters are interior. -/
theorem canonical_parameters (R : ℝ) (hR : 1 < R) :
    0 < familyRho R ∧ 0 < familyZ R ∧ familyZ R < 1 ∧ 0 < familyG R := by
  apply PIPLength.canonical_parameters <;> assumption

/-- Proposition 2.3: canonical contrast intensities. -/
theorem canonical_intensities (R : ℝ) (hR : R + 3 ≠ 0) :
    gapIntensity (familyRho R) (1 / 2) = familyG R ∧
    mismatchIntensity (familyRho R) (1 / 2) (familyZ R) = (familyG R) ^ 2 ∧
    matchIntensity (familyRho R) (1 / 2) (familyZ R) = R * (familyG R) ^ 2 := by
  apply PIPLength.canonical_intensities <;> assumption

/-- Proposition 2.3: continuous-time canonical realization. -/
theorem canonical_positive_model (R : ℝ) (hR : 1 < R) :
    0 < familyRho R ∧ 0 < familyG R ∧
    ∃ t s : ℝ, 0 < t ∧ 0 < s ∧
      Real.exp (-t) * Real.exp (-t) = (1 / 2 : ℝ) ∧
      Real.exp (-(s * t)) * Real.exp (-(s * t)) = familyZ R := by
  apply PIPLength.canonical_positive_model <;> assumption

/-- Proposition 2.3: prescribed-ratio parameters are interior. -/
theorem prescribed_ratio_parameters (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hprod : ρ < r * (r + 1)) :
    0 < r / (r + 1) ∧ r / (r + 1) < 1 ∧
    0 < 1 - ρ / (r * (r + 1)) ∧ 1 - ρ / (r * (r + 1)) < 1 ∧
    1 < 4 * r * (r + 1) / ρ - 3 ∧ 0 < ρ / (4 * (r + 1)) := by
  apply PIPLength.prescribed_ratio_parameters <;> assumption

/-- Proposition 2.3: prescribed-ratio intensities. -/
theorem prescribed_ratio_intensities (ρ r : ℝ)
    (hρ : ρ ≠ 0) (hr : r ≠ 0) (hr₁ : r + 1 ≠ 0) :
    gapIntensity ρ (r / (r + 1)) = ρ / (4 * (r + 1)) ∧
    mismatchIntensity ρ (r / (r + 1)) (1 - ρ / (r * (r + 1))) =
      (ρ / (4 * (r + 1))) ^ 2 ∧
    matchIntensity ρ (r / (r + 1)) (1 - ρ / (r * (r + 1))) =
      (4 * r * (r + 1) / ρ - 3) * (ρ / (4 * (r + 1))) ^ 2 := by
  apply PIPLength.prescribed_ratio_intensities <;> assumption

/-- Proposition 2.3: unbounded contrast at fixed insertion/deletion ratio. -/
theorem prescribed_ratio_unbounded (ρ M : ℝ) (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ ρ < r * (r + 1) ∧
      M < 4 * r * (r + 1) / ρ - 3 := by
  apply PIPLength.prescribed_ratio_unbounded <;> assumption

/-- Lemma 3.1: actual alignment paths induce ordered matchings. -/
theorem GridPath_matching (p : GridPath) : IsRectMatching p.rows p.cols p.pairs := by
  apply PIPLength.GridPath.matching <;> assumption

/-- Lemma 3.1: exact column count. -/
theorem GridPath_columns_add_pairs (p : GridPath) :
    p.columns + p.pairs.card = p.rows + p.cols := by
  apply PIPLength.GridPath.columns_add_pairs <;> assumption

/-- Lemma 3.1: actual path product factorization. -/
theorem GridPath_raw_factorization (p : GridPath) (N : ℕ) (g R : ℝ) :
    p.raw N g R = g ^ (p.rows + p.cols - 2 * p.pairs.card) *
      ∏ a ∈ p.pairs, pairWeight g R N a.1 a.2 := by
  apply PIPLength.GridPath.raw_factorization <;> assumption

/-- Lemma 3.1: original score equals matching score. -/
theorem GridPath_square_score {n : ℕ} (p : GridPath) (hx : p.rows = n)
    (hy : p.cols = n) (g R : ℝ) : p.score n g R = matchingScore n g R p.pairs := by
  apply PIPLength.GridPath.square_score <;> assumption

/-- Lemma 3.1: literal diagonal witnesses. -/
theorem completionPath_data (p r : ℕ) :
    (completionPath p r).rows = p + r ∧ (completionPath p r).cols = p + r ∧
      (completionPath p r).pairs = diagonal p := by
  apply PIPLength.completionPath_data <;> assumption

/-- Lemma 3.1: literal endpoint witness. -/
theorem endpointPath_data (r : ℕ) :
    (endpointPath r).rows = r + 1 ∧ (endpointPath r).cols = r + 1 ∧
      (endpointPath r).pairs = {(0, r)} := by
  apply PIPLength.endpointPath_data <;> assumption

/-- Lemma 3.2: identity pair forces a singleton matching. -/
theorem endpoint_forces_singleton {n : ℕ} {s : Matching} (hn : 1 ≤ n)
    (hs : IsMatching n s) (he : endpoint n ∈ s) : s = {endpoint n} := by
  apply PIPLength.endpoint_forces_singleton <;> assumption

/-- Lemma 3.2: full identity-count classification. -/
theorem identities_classification {n : ℕ} {s : Matching} (hn : 1 ≤ n)
    (hs : IsMatching n s) :
    identities n s = if s = {endpoint n} then 1 else 0 := by
  apply PIPLength.identities_classification <;> assumption

/-- Lemma 3.1: normalized score identity. -/
theorem matching_score_factorization {n : ℕ} {s : Matching} (hs : IsMatching n s)
    (g R : ℝ) : matchingScore n g R s = g ^ (2 * n) * normalizedScore n R s := by
  apply PIPLength.matching_score_factorization <;> assumption

/-- Theorem 3.3: matching score optimum. -/
theorem exact_length_profile {n k : ℕ} {R : ℝ} (hn : 1 ≤ n)
    (hk₁ : n ≤ k) (hk₂ : k ≤ 2 * n) (hR : 1 ≤ R) :
    IsGreatest {v : ℝ | ∃ s : Matching, IsMatching n s ∧
      2 * n - s.card = k ∧ normalizedScore n R s = v}
      (lengthProfile n R k) := by
  apply PIPLength.exact_length_profile <;> assumption

/-- Theorem 3.3: exact original alignment-path optimum at every length. -/
theorem exact_grid_path_profile {n k : ℕ} {R g : ℝ} (hn : 1 ≤ n)
    (hk₁ : n ≤ k) (hk₂ : k ≤ 2 * n) (hR : 1 ≤ R) (hg : 0 ≤ g) :
    IsGreatest {v : ℝ | ∃ a : GridPath, a.rows = n ∧ a.cols = n ∧
      a.columns = k ∧ a.score n g R = v}
      (g ^ (2 * n) * lengthProfile n R k) := by
  apply PIPLength.exact_grid_path_profile <;> assumption

/-- Corollary 4.1: exact three-letter profile. -/
theorem profile_three (R : ℝ) :
    lengthProfile 3 R 3 = 1 / 6 ∧ lengthProfile 3 R 4 = 1 / 24 ∧
    lengthProfile 3 R 5 = R / 120 ∧ lengthProfile 3 R 6 = 1 / 720 := by
  apply PIPLength.profile_three <;> assumption

/-- Corollary 4.1: failure of unimodality. -/
theorem three_not_unimodal {R : ℝ} (hR : 20 < R) :
    ¬UnimodalOn (lengthProfile 3 R) 3 6 := by
  apply PIPLength.three_not_unimodal <;> assumption

/-- Corollary 4.1: unique global maximizing length. -/
theorem three_global_peak {R : ℝ} (hR : 20 < R) :
    ∀ k, 3 ≤ k → k ≤ 6 → k ≠ 5 →
      lengthProfile 3 R k < lengthProfile 3 R 5 := by
  apply PIPLength.three_global_peak <;> assumption

/-- Corollary 4.1: exact loss ratio. -/
theorem first_drop_ratio (R : ℝ) :
    lengthProfile 3 R 5 / lengthProfile 3 R 3 = R / 20 := by
  apply PIPLength.first_drop_ratio <;> assumption

/-- Corollary 4.1: unbounded first-decrease loss. -/
theorem first_drop_unbounded (C : ℝ) (hC : 0 < C) :
    ∃ R : ℝ, 20 < R ∧ ¬UnimodalOn (lengthProfile 3 R) 3 6 ∧
      C * lengthProfile 3 R 3 < lengthProfile 3 R 5 := by
  apply PIPLength.first_drop_unbounded <;> assumption

/-- Corollary 4.2: no fixed number of declines guarantees safety. -/
theorem no_fixed_patience (h : ℕ) (hh : 1 ≤ h) :
    ∃ n : ℕ, ∃ R : ℝ, 2 ≤ n ∧ 1 < R ∧
      (∀ j, j < h → lengthProfile n R (n + j + 1) < lengthProfile n R (n + j)) ∧
      lengthProfile n R (n + h + 1) = 2 * lengthProfile n R n := by
  apply PIPLength.no_fixed_patience <;> assumption

/-- Corollary 4.2: delayed peak is uniquely global. -/
theorem hidden_peak_unique {n : ℕ} {R : ℝ} (hn : 2 ≤ n)
    (hR : ((2 * n - 1).factorial : ℝ) / (n.factorial : ℝ) < R) :
    ∀ k, n ≤ k → k ≤ 2 * n → k ≠ 2 * n - 1 →
      lengthProfile n R k < lengthProfile n R (2 * n - 1) := by
  apply PIPLength.hidden_peak_unique <;> assumption

/-- Lemma 5.1: suffix DP gives the exact raw maximum. -/
theorem rawBest_exact {α β : Type*} (w : Weights α β)
    (hw : NonnegativeWeights w) (x : List α) (y : List β) :
    IsGreatest {v : ℝ | ∃ a : Alignment α β x y, a.raw w = v} (rawBest w x y) := by
  apply PIPLength.rawBest_exact <;> assumption

/-- Lemma 5.1: minimum suffix-column count. -/
theorem Alignment_lengths_le_columns {α β : Type*} {x : List α} {y : List β}
    (a : Alignment α β x y) : x.length ≤ a.columns ∧ y.length ≤ a.columns := by
  apply PIPLength.Alignment.lengths_le_columns <;> assumption

/-- Lemma 5.1: factorial-aware suffix bound. -/
theorem Alignment_suffix_bound {α β : Type*} (w : Weights α β)
    (hw : NonnegativeWeights w) {x : List α} {y : List β}
    (a : Alignment α β x y) (k : ℕ) : a.suffixScore w k ≤ suffixBound w x y k := by
  apply PIPLength.Alignment.suffix_bound <;> assumption

/-- Theorem 5.2: coverage of every longer complete alignment. -/
theorem frontier_covers_all_longer {α β : Type*} (w : Weights α β)
    (hw : NonnegativeWeights w) :
    ∀ (h k : ℕ) (x : List α) (y : List β) (a : Alignment α β x y),
      h < a.columns → a.suffixScore w k ≤ frontierUpper w h k x y := by
  apply PIPLength.frontier_covers_all_longer <;> assumption

/-- Theorem 5.2: certified stopping preserves the optimum. -/
theorem global_stopping_certificate {α β : Type*} (w : Weights α β)
    (hw : NonnegativeWeights w) (h k : ℕ) (x : List α) (y : List β) (B : ℝ)
    (hcert : frontierUpper w h k x y ≤ B) :
    ∀ a : Alignment α β x y, h < a.columns → a.suffixScore w k ≤ B := by
  apply PIPLength.global_stopping_certificate <;> assumption

/-- Theorem 5.2: strict stopping excludes omitted ties. -/
theorem strict_stopping_certificate {α β : Type*} (w : Weights α β)
    (hw : NonnegativeWeights w) (h k : ℕ) (x : List α) (y : List β) (B : ℝ)
    (hcert : frontierUpper w h k x y < B) :
    ∀ a : Alignment α β x y, h < a.columns → a.suffixScore w k < B := by
  apply PIPLength.strict_stopping_certificate <;> assumption

/-- Proposition 5.3: literal expansion of the legal prefix frontier. -/
theorem frontier_expansion {α β : Type*} (w : Weights α β)
    (hw : NonnegativeWeights w) :
    ∀ (h k : ℕ) (x : List α) (y : List β),
      frontierUpper w h k x y =
        maxZero ((prefixFrontier w h k x y).map (FrontierEntry.bound w (k + h))) := by
  apply PIPLength.frontier_expansion <;> assumption

/-- Proposition 5.3: finite maximum grouped by residual state. -/
theorem maxZero_group_by {γ κ : Type*} [DecidableEq κ]
    (xs : List γ) (key : γ → κ) (value : γ → ℝ) (tail : κ → ℝ)
    (keys : List κ) (hcover : ∀ a ∈ xs, key a ∈ keys)
    (htail : ∀ q, 0 ≤ tail q) :
    maxZero (xs.map fun a => value a * tail (key a)) =
      maxZero (keys.map fun q => maxZero (groupedValues xs key value q) * tail q) := by
  apply PIPLength.maxZero_group_by <;> assumption

/-- Proposition 5.3: grouping the prefix frontier. -/
theorem frontier_grouping {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : Weights α β) (hw : NonnegativeWeights w) (k : ℕ)
    (xs : List (FrontierEntry α β)) :
    maxZero (xs.map (FrontierEntry.bound w k)) = forwardScan w k xs := by
  apply PIPLength.frontier_grouping <;> assumption

/-- Proposition 5.3: exact forward-scan identity. -/
theorem frontier_scan {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : Weights α β) (hw : NonnegativeWeights w) (h k : ℕ)
    (x : List α) (y : List β) :
    frontierUpper w h k x y =
      forwardScan w (k + h) (prefixFrontier w h k x y) := by
  apply PIPLength.frontier_scan <;> assumption

/-- Proposition 5.3: the forward scan certifies every longer alignment. -/
theorem forward_scan_stopping_certificate {α β : Type*}
    [DecidableEq α] [DecidableEq β] (w : Weights α β)
    (hw : NonnegativeWeights w) (h : ℕ) (x : List α) (y : List β) (B : ℝ)
    (hcert : forwardScan w h (prefixFrontier w h 0 x y) ≤ B) :
    ∀ a : Alignment α β x y, h < a.columns → a.suffixScore w 0 ≤ B := by
  apply PIPLength.forward_scan_stopping_certificate <;> assumption

end
end PIPLengthChallenge
