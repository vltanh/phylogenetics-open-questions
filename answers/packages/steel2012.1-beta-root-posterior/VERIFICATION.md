# Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

## Scope

The decision targets use normalized nonnegative edge scores. Minimum-cardinality coverage requires the prefix to reach the target and the preceding prefix to fall short. The model uses known finite β>−2 and an exact unrooted labelled tree. The conditional optimum on each observed topology is different from an unconditional asymptotic success rate.

## Argument

Subtree-size comparisons propagate local updates to the specified phase extrema. A maximum posterior edge wins the single-guess decision. A threshold exchange bounds the score of every set no larger than the preceding prefix.

## Independent tests

Literal graph enumeration through seven taxa compares every root likelihood with products of the Gibbs split probabilities. The normalizer check evaluates the finite sums directly through 80 taxa. Tests include posterior normalization, minimum coverage and rejection of malformed trees.

## Paper and Lean correspondence

| Paper statement | Literal Lean result |
|---|---|
| Theorem 1: candidate leaf counts, count, and relative scores | `Tree.allRootings_leaves`, `Tree.allRootings_count`, `Tree.branchScores_correct`, `Tree.allScores_correct` |
| Theorem 1: posterior from actual likelihoods | `Tree.beta_mass_score`, `beta_root_posterior`, `posterior_scale`, `posterior_sum` |
| Theorem 1: conditional optimality and coverage certificate | `map_optimal`, `map_attained`, `threshold_set_maximal`, `minimum_cardinality_coverage` |
| Lemma 2: actual finite normalizer and recurrence | `normalizerIndex_step`, `psiIndex_ratio`, `psi_ratio` |
| Lemma 3: sharp scalar transition | `threshold_identity`, `increment_identity`, `psiIndex_strictAnti`, `psiIndex_strictMono`, `psiIndex_pda` |
| Equations (4)–(7): likelihood and adjacent-root factors | `Tree.mass_score`, `Tree.beta_mass_score`, `Tree.root_move_ratio`, auxiliary `Tree.vertex_ratio` |
| Theorem 4(1): central comparison and supplied-centroid certificate | `Tree.central_sector_order`, `Tree.central_sector_strict`, `Tree.centroid_root_maximum` |
| Theorem 4(2): uniform PDA candidate posterior | `Tree.score_constant`, `Tree.score_pda`, `pda_root_posterior` |
| Theorem 4(3): explicit improving internal-root move | `Tree.interior_root_improves` (and `Tree.peripheral_sector_strict`) |

The Lean definitions are literal recursive rooted trees, finite split normalizers, products of split likelihoods, root moves, and candidate traversals. Neither posterior correctness nor score monotonicity nor centroid optimality is supplied as an assumption. Component leaf counts and the parameter inequalities are the explicit, checkable hypotheses of the stated certificates.

## Boundaries

The graph interpretation of the literal traversal is explained by its two-branch recursion; a separate graph-equivalence theorem, centroid-existence proof, all-maximizer converse and tie classification are not formal targets or numbered new results in the paper. Label distinctness is unnecessary for the algebraic tree theorems; the application uses distinct labels. Candidate positions remain distinct even when rooted shapes coincide.

The normalization identity is formalized for finite candidate likelihoods, not through a measure-theoretic conditional-distribution API. The identification of the supplied split law with Aldous's model is a cited existing representation. The Python program is not extracted from Lean. Its O(n) arithmetic count and O(n log n) sorting count are ordinary implementation accounting, not a mechanized complexity theorem. Rational bit complexity is not bounded.
