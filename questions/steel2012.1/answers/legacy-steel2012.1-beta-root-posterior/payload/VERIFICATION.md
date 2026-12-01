# Verification and exact formal scope

**Lean status: source-reviewed, not compiled or kernel-checked.** The user requested a verified draft without compilation. Verification here consists of independent mathematical review, exact computational checks, definition/statement synchronization, and metadata/archive validation. It does not certify elaboration.

## Executed checks

1. `python checks/verify.py`: PASS. Exhaustive labelled unrooted binary graphs through n = 7, six beta values (-7/4, -3/2, -5/4, -1, 0, 2), 6,414 graph–parameter pairs and 68,778 root probability comparisons. The independent oracle directly multiplies the original Gibbs split probabilities at every root; it does not use the optimized scalar recurrence or reroot formula. The verifier also compares 474 scalar factors to their original finite normalizer sums through n = 80, checks posterior sums and coverage minimality, and rejects malformed tree inputs.
2. `python checks/sync_palomar.py --check`: PASS. All 30 target statements are extracted verbatim from the proof modules. Challenge and Solution share identical definitions. Solution contains the complete literal proof source under the Challenge namespace and imports only Mathlib; it does not rely on a type-changing wrapper around a separately defined inductive tree. Zero admissions/custom axioms in implementation and Solution. Challenge has exactly 30 deliberate holes.
3. `python checks/validate_metadata.py`: validates the metadata against the bundled official v0.4 schema snapshot and checks every alignment target against the Comparator configuration.
4. `python checks/package.py --check`: verifies archive membership and SHA-256 hashes against the current source files, excluding transient build/cache artifacts.
5. The PDF was built from the provided LaTeX source, inspected for readability, and its text checked for unresolved references and missing glyphs.

The exact graph tests are independent evidence for the implementation and mathematics; they do not establish the all-n theorem. That argument is given in the paper and draft Lean sources.

## Paper–Lean correspondence

| Paper statement | Literal Lean result |
| --- | --- |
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

A separate agent reviewed the normalizer, monotonicity, root ratios, candidate traversal, centroid proof, peripheral improvement and finite decision arguments. Its findings led to adding `noncomputable section`, making tree-size indices explicit, adding PDA uniformity, and narrowing the paper's graph claims to the exact finite certificates. No mathematical blocker remained in that review. Source review does not rule out elaboration errors.

## Not executed

No Lean compilation, kernel check, `#print axioms` run, Comparator run, NanoDa run, human peer review, or Palomar submission has taken place. The audit file and pinned dependency manifest are provided for those checks. Standard permitted axioms are `propext`, `Quot.sound`, and `Classical.choice`; actual elaborated axiom dependencies have not been measured.
