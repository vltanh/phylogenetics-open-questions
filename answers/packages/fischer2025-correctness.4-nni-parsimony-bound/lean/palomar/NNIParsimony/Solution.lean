import NNIParsimony.Correlation

set_option autoImplicit false

namespace NNIParsimonyChallenge
open NNIParsimony Polynomial

/-- Lemma 2.1: actual rooted tree profiles. -/
theorem tree_profile (t : BTree) : profile (outcomes t) =
    ⟨fibPoly t.leaves, fibPoly t.leaves, 2 * X * fibPoly (t.leaves - 1)⟩ := by
  exact NNIParsimony.tree_profile t

/-- Lemma 2.1: singleton polynomial is a path polynomial. -/
theorem fib_as_path (n : ℕ) (hn : 0 < n) : fibPoly n = pathPoly (n - 2) := by
  exact NNIParsimony.fib_as_path n hn

/-- Path coefficient formula (eq:pathcoeff). -/
theorem path_coeff (n j : ℕ) : (pathPoly n).coeff j = pathCoeff n j := by
  exact NNIParsimony.path_coeff n j

/-- Consecutive path coefficients (eq:ratio). -/
theorem path_ratio (n j : ℕ) (h : 2 * j ≤ n) :
    ((j + 1 : ℕ) : ℤ) * ((n - j + 1 : ℕ) : ℤ) * pathCoeff n (j + 1) =
      2 * ((n - 2*j + 1 : ℕ) : ℤ) * ((n - 2*j : ℕ) : ℤ) * pathCoeff n j := by
  exact NNIParsimony.path_ratio n j h

/-- Lemma 3.1: strict path growth. -/
theorem path_coeff_increasing (n j : ℕ) (h : 3*j + 1 ≤ n) :
    (pathPoly n).coeff j < (pathPoly n).coeff (j + 1) := by
  exact NNIParsimony.path_coeff_increasing n j h

/-- Lemma 3.1: negative boundary. -/
theorem path_coeff_boundary_decreasing (j : ℕ) :
    (pathPoly (3*j)).coeff (j + 1) < (pathPoly (3*j)).coeff j := by
  exact NNIParsimony.path_coeff_boundary_decreasing j

/-- Lemma 3.2: path joining identity. -/
theorem path_join (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    pathPoly a * pathPoly b = pathPoly (a + b) +
      4 * X ^ 2 * pathPoly (a - 2) * pathPoly (b - 2) := by
  exact NNIParsimony.path_join a b ha hb

/-- Theorem 3.3: general path-forest lower bound. -/
theorem forest_gap_lower (ns : List ℕ) (j : ℕ) (hn : 3 * j + 1 ≤ ns.sum) :
    coeffGap (pathPoly ns.sum) j ≤ coeffGap (forestPoly ns) j := by
  exact NNIParsimony.forest_gap_lower ns j hn

/-- Theorem 3.3: strict coefficient growth. -/
theorem forest_coeff_increasing (ns : List ℕ) (j : ℕ) (hn : 3 * j + 1 ≤ ns.sum) :
    (forestPoly ns).coeff j < (forestPoly ns).coeff (j + 1) := by
  exact NNIParsimony.forest_coeff_increasing ns j hn

/-- Lemma 2.2: actual NNI generating identity. -/
theorem nni_gap_paths (a b c d : BTree) :
    nniGap a b c d = 2 * (X - X ^ 2) * forestPoly (pathSizes a b c d) := by
  exact NNIParsimony.nni_gap_paths a b c d

/-- Exact-score coefficient difference (eq:coefficientgap). -/
theorem nni_gap_coefficient (a b c d : BTree) (j : ℕ) :
    (nniGap a b c d).coeff (j + 2) =
      2 * coeffGap (forestPoly (pathSizes a b c d)) j := by
  exact NNIParsimony.nni_gap_coefficient a b c d j

/-- Theorem 1.1: unrestricted k=1 case. -/
theorem nni_gap_one (a b c d : BTree) : (nniGap a b c d).coeff 1 = 2 := by
  exact NNIParsimony.nni_gap_one a b c d

/-- Theorem 1.1: sharp uniform sufficient threshold. -/
theorem nni_positive (a b c d : BTree) (k : ℕ) (hk : 2 ≤ k)
    (hn : 3 * k + 3 ≤ a.leaves + b.leaves + c.leaves + d.leaves) :
    0 < (nniGap a b c d).coeff k := by
  exact NNIParsimony.nni_positive a b c d k hk hn

/-- Theorem 1.1: edge-specific singleton improvement. -/
theorem nni_positive_with_singletons (a b c d : BTree) (k : ℕ) (hk : 2 ≤ k)
    (hn : 3 * k + 3 ≤ a.leaves + b.leaves + c.leaves + d.leaves +
      singletonBranches a b c d) :
    0 < (nniGap a b c d).coeff k := by
  exact NNIParsimony.nni_positive_with_singletons a b c d k hk hn

/-- Theorem 1.1: counterexample has n=3k+2 leaves. -/
theorem sharp_family_size (j : ℕ) :
    cherry.leaves + cherry.leaves + cherry.leaves + (caterpillar (3 * j + 1)).leaves =
      3 * (j + 2) + 2 := by
  exact NNIParsimony.sharp_family_size j

/-- Theorem 1.1: explicit family has a better neighbor. -/
theorem sharp_family_negative (j : ℕ) :
    (nniGap cherry cherry cherry (caterpillar (3 * j + 1))).coeff (j + 2) < 0 := by
  exact NNIParsimony.sharp_family_negative j

/-- Lemma 4.1: support of one path. -/
theorem path_support (n j : ℕ) :
    0 < (pathPoly n).coeff j ↔ j ≤ (n + 1) / 2 := by
  exact NNIParsimony.path_support n j

/-- Lemma 4.1: exact support of any path forest. -/
theorem forest_support (ns : List ℕ) (j : ℕ) :
    0 < (forestPoly ns).coeff j ↔
      j ≤ (ns.map (fun n => (n + 1) / 2)).sum := by
  exact NNIParsimony.forest_support ns j

/-- Cumulative telescoping identity (eq:cumulative). -/
theorem nni_cumulative_gap (a b c d : BTree) (j : ℕ) :
    (∑ k ∈ Finset.range (j + 2), (nniGap a b c d).coeff k) =
      2 * (forestPoly (pathSizes a b c d)).coeff j := by
  exact NNIParsimony.nni_cumulative_gap a b c d j

/-- Theorem 1.2: every cumulative gap is nonnegative. -/
theorem nni_cumulative_nonnegative (a b c d : BTree) (j : ℕ) :
    0 ≤ ∑ k ∈ Finset.range (j + 2), (nniGap a b c d).coeff k := by
  exact NNIParsimony.nni_cumulative_nonnegative a b c d j

/-- Theorem 1.2: complete strictness criterion. -/
theorem nni_cumulative_criterion (a b c d : BTree) (j : ℕ) :
    0 < (∑ k ∈ Finset.range (j + 2), (nniGap a b c d).coeff k) ↔
      j ≤ (a.leaves - 1) / 2 + (b.leaves - 1) / 2 +
        (c.leaves - 1) / 2 + (d.leaves - 1) / 2 := by
  exact NNIParsimony.nni_cumulative_criterion a b c d j

/-- Theorem 1.2: complete tie criterion. -/
theorem nni_cumulative_tie_iff (a b c d : BTree) (j : ℕ) :
    (∑ k ∈ Finset.range (j + 2), (nniGap a b c d).coeff k) = 0 ↔
      (a.leaves - 1) / 2 + (b.leaves - 1) / 2 +
        (c.leaves - 1) / 2 + (d.leaves - 1) / 2 < j := by
  exact NNIParsimony.nni_cumulative_tie_iff a b c d j

/-- Theorem 1.2: sharp uniform cumulative cutoff. -/
theorem nni_cumulative_positive (a b c d : BTree) (k : ℕ) (hk : 1 ≤ k)
    (hn : 2 * k + 5 ≤ a.leaves + b.leaves + c.leaves + d.leaves) :
    0 < ∑ j ∈ Finset.range (k + 1), (nniGap a b c d).coeff j := by
  exact NNIParsimony.nni_cumulative_positive a b c d k hk hn

/-- Theorem 1.2: unrestricted k=1 cumulative gap. -/
theorem nni_cumulative_one (a b c d : BTree) :
    (∑ k ∈ Finset.range 2, (nniGap a b c d).coeff k) = 2 := by
  exact NNIParsimony.nni_cumulative_one a b c d

/-- Theorem 1.2: tie example has n=2k+4 leaves. -/
theorem cumulative_sharp_family_size (j : ℕ) :
    cherry.leaves + cherry.leaves + cherry.leaves +
      (caterpillar (2 * j + 1)).leaves = 2 * (j + 2) + 4 := by
  exact NNIParsimony.cumulative_sharp_family_size j

/-- Theorem 1.2: explicit cumulative tie family. -/
theorem cumulative_sharp_family_tie (j : ℕ) :
    (∑ k ∈ Finset.range (j + 3),
      (nniGap cherry cherry cherry (caterpillar (2 * j + 1))).coeff k) = 0 := by
  exact NNIParsimony.cumulative_sharp_family_tie j

/-- Lemma 5.1: actual complete score distribution. -/
theorem tree_score_generating (t : BTree) :
    scoreGenerating t = 2 * fibPoly t.leaves + 2 * X * fibPoly (t.leaves - 1) := by
  exact NNIParsimony.tree_score_generating t

/-- Lemma 5.1: every score statistic is shape independent. -/
theorem tree_score_equidistributed (t u : BTree) (hn : t.leaves = u.leaves)
    (e : CharacterIndex t ≃ CharacterIndex u) :
    ScoreEquidistributed (characterScore t) (fun i => characterScore u (e i)) := by
  exact NNIParsimony.tree_score_equidistributed t u hn e

/-- Lemma 5.2: quantitative finite cutoff rearrangement. -/
theorem finite_cumulative_gap_bound {α : Type*} [Fintype α] (f g : α → ℕ)
    (h : ScoreEquidistributed f g) (k : ℕ) :
    ((thresholdCrossings f g k).card : ℝ) ≤ cumulativeGap f g k := by
  exact NNIParsimony.finite_cumulative_gap_bound f g h k

/-- Lemma 5.2: finite cutoff equality characterization. -/
theorem finite_cumulative_eq_zero_iff {α : Type*} [Fintype α] (f g : α → ℕ)
    (h : ScoreEquidistributed f g) (k : ℕ) :
    cumulativeGap f g k = 0 ↔ ∀ i, f i ≤ k ↔ g i ≤ k := by
  exact NNIParsimony.finite_cumulative_eq_zero_iff f g h k

/-- Theorem 1.3: quantitative global cumulative bound. -/
theorem global_cumulative_gap_bound (t u : BTree) (hn : t.leaves = u.leaves)
    (e : CharacterIndex t ≃ CharacterIndex u) (k : ℕ) :
    ((thresholdCrossings (characterScore t) (fun i => characterScore u (e i)) k).card : ℝ) ≤
      cumulativeGap (characterScore t) (fun i => characterScore u (e i)) k := by
  exact NNIParsimony.global_cumulative_gap_bound t u hn e k

/-- Theorem 1.3: global weak cumulative correctness. -/
theorem global_cumulative_nonnegative (t u : BTree) (hn : t.leaves = u.leaves)
    (e : CharacterIndex t ≃ CharacterIndex u) (k : ℕ) :
    0 ≤ cumulativeGap (characterScore t) (fun i => characterScore u (e i)) k := by
  exact NNIParsimony.global_cumulative_nonnegative t u hn e k

/-- Theorem 1.3: exact global cumulative equality criterion. -/
theorem global_cumulative_eq_zero_iff (t u : BTree) (hn : t.leaves = u.leaves)
    (e : CharacterIndex t ≃ CharacterIndex u) (k : ℕ) :
    cumulativeGap (characterScore t) (fun i => characterScore u (e i)) k = 0 ↔
      ∀ i, characterScore t i ≤ k ↔ characterScore u (e i) ≤ k := by
  exact NNIParsimony.global_cumulative_eq_zero_iff t u hn e k

/-- Theorem 1.4 proof: decomposition into cutoff weights. -/
theorem weight_layer_decomposition (w : ℕ → ℝ) (m a : ℕ) (ha : a ≤ m) :
    w a = w m + ∑ k ∈ Finset.range m, if a ≤ k then w k - w (k + 1) else 0 := by
  exact NNIParsimony.weight_layer_decomposition w m a ha

/-- Weighted gap decomposition (eq:weighted). -/
theorem finite_weighted_decomposition {α : Type*} [Fintype α] (f g : α → ℕ)
    (h : ScoreEquidistributed f g) (w : ℕ → ℝ) (m : ℕ) (hf : ∀ i, f i ≤ m) :
    weightedGap f g w =
      ∑ k ∈ Finset.range m, (w k - w (k + 1)) * cumulativeGap f g k := by
  exact NNIParsimony.finite_weighted_decomposition f g h w m hf

/-- Theorem 1.4: global nonincreasing-weight correctness. -/
theorem global_weighted_nonnegative (t u : BTree) (hn : t.leaves = u.leaves)
    (e : CharacterIndex t ≃ CharacterIndex u) (w : ℕ → ℝ) (hw : Antitone w) :
    0 ≤ weightedGap (characterScore t) (fun i => characterScore u (e i)) w := by
  exact NNIParsimony.global_weighted_nonnegative t u hn e w hw

/-- Theorem 1.4: equality at all positive weight drops. -/
theorem global_weighted_eq_zero_iff (t u : BTree) (hn : t.leaves = u.leaves)
    (e : CharacterIndex t ≃ CharacterIndex u) (w : ℕ → ℝ) (hw : Antitone w) :
    weightedGap (characterScore t) (fun i => characterScore u (e i)) w = 0 ↔
      ∀ k < t.leaves, w (k + 1) < w k →
        ∀ i, characterScore t i ≤ k ↔ characterScore u (e i) ≤ k := by
  exact NNIParsimony.global_weighted_eq_zero_iff t u hn e w hw

/-- Lemma 6.1: actual endpoint-conditioned Fitch profiles. -/
theorem spine_profile_difference (bs : List BTree) :
    (profile (spineOutcomes bs .zero)).zero -
        (profile (spineOutcomes bs .one)).zero = forestPoly (correlationSizes bs) ∧
    (profile (spineOutcomes bs .zero)).one -
        (profile (spineOutcomes bs .one)).one = -forestPoly (correlationSizes bs) ∧
    (profile (spineOutcomes bs .zero)).both -
        (profile (spineOutcomes bs .one)).both = 0 := by
  exact NNIParsimony.spine_profile_difference bs

/-- Lemma 6.1: signed endpoint generating function. -/
theorem endpoint_correlation_formula (bs : List BTree) :
    endpointCorrelation bs = 2 * (1 - X) * forestPoly (correlationSizes bs) := by
  exact NNIParsimony.endpoint_correlation_formula bs

/-- Lemma 6.1: exact cumulative two-leaf statistic. -/
theorem endpoint_cumulative_formula (bs : List BTree) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (endpointCorrelation bs).coeff j) =
      2 * (forestPoly (correlationSizes bs)).coeff k := by
  exact NNIParsimony.endpoint_cumulative_formula bs k

/-- Lemma 6.2: path separator identity. -/
theorem path_separator (a b : ℕ) :
    pathPoly (a + b + 1) = pathPoly a * pathPoly b +
      2 * X * (pathPoly (a - 1) * pathPoly (b - 1)) := by
  exact NNIParsimony.path_separator a b

/-- Lemma 6.2: coefficientwise domination by one path. -/
theorem forest_separated_upper (ns : List ℕ) (k : ℕ) :
    (forestPoly ns).coeff k ≤ (pathPoly (separatedSpan ns)).coeff k := by
  exact NNIParsimony.forest_separated_upper ns k

/-- Lemma 6.2: strict coefficient domination at the cutoff. -/
theorem forest_separated_strict (a b : ℕ) (ns : List ℕ) (k : ℕ)
    (hk : 1 ≤ k) (hn : 2 * k ≤ separatedSpan (a :: b :: ns)) :
    (forestPoly (a :: b :: ns)).coeff k <
      (pathPoly (separatedSpan (a :: b :: ns))).coeff k := by
  exact NNIParsimony.forest_separated_strict a b ns k hk hn

/-- Theorem 6.3: universal upper bound for the two-leaf statistic. -/
theorem endpoint_cumulative_upper (bs : List BTree) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (endpointCorrelation bs).coeff j) ≤
      2 * (pathPoly (separatedSpan (correlationSizes bs))).coeff k := by
  exact NNIParsimony.endpoint_cumulative_upper bs k

/-- Theorem 6.3: exact leaf-count correspondence. -/
theorem correlation_span_leaves (bs : List BTree) (hbs : bs ≠ []) :
    separatedSpan (correlationSizes bs) + 3 = 2 + (bs.map BTree.leaves).sum := by
  exact NNIParsimony.correlation_span_leaves bs hbs

/-- Theorem 6.3: cherry recognition at n >= 2k+3. -/
theorem endpoint_cherry_leaf_threshold (bs : List BTree) (hbs : bs ≠ [])
    (k : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 3 ≤ 2 + (bs.map BTree.leaves).sum) :
    (∑ j ∈ Finset.range (k + 1), (endpointCorrelation bs).coeff j) =
        2 * (pathPoly ((bs.map BTree.leaves).sum - 1)).coeff k ↔
      bs.length = 1 := by
  exact NNIParsimony.endpoint_cherry_leaf_threshold bs hbs k hk hn

/-- Theorem 6.3: noncherry tie family has n=2k+2 leaves. -/
theorem endpoint_sharp_family_size (j : ℕ) :
    2 + ([cherry, caterpillar (2 * j + 1)].map BTree.leaves).sum =
      2 * (j + 2) + 2 := by
  exact NNIParsimony.endpoint_sharp_family_size j

/-- Theorem 6.3: explicit noncherry ties at the boundary. -/
theorem endpoint_sharp_family_tie (j : ℕ) :
    (∑ k ∈ Finset.range (j + 3),
      (endpointCorrelation [cherry, caterpillar (2 * j + 1)]).coeff k) =
      2 * (pathPoly (2 * j + 3)).coeff (j + 2) := by
  exact NNIParsimony.endpoint_sharp_family_tie j

end NNIParsimonyChallenge
