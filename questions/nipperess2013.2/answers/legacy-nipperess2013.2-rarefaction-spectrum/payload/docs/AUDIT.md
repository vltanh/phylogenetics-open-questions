# Source and proof audit

## Original question

`nipperess2013.2`, Nipperess–Matsen (2013), discussion p. 571: sensitivity of the PD rarefaction curve to tree shape and the allocation of individuals among species. The author-hosted [published PDF](https://matsen.fhcrc.org/papers/nipperess2013mean.pdf) was read, including its definition of arbitrary interior marks, multiplicity, snips, and rooted versus unrooted PD.

The package uses exactly uniform sampling without replacement from the fixed observed marks. It does not add a multinomial population model, independence between branches, a clock assumption, binary-tree restriction to the characterization, or a fixed bound on population size.

## Later work and attribution

The forward expectation formulas are explicitly Proposition 1 (credited), not a claimed new result. Chao et al. (2015), DOI `10.1111/2041-210X.12247`, define aggregate branch lengths `g_k` at sample branch frequency `k`; our rooted spectrum is the same quantity under an index reversal. Nipperess (2016), DOI `10.1007/978-3-319-22461-9_10`, expands the forward formulation and discusses curve interpretation. Bryant–Klaere (2012), DOI `10.1007/s00285-011-0409-5`, is related background on invertible PD transforms. Generic binomial inversion, finite-sample counting, and dimension arguments are credited as standard mathematics.

Primary-source searches on 2026-11-29 included combinations of “phylogenetic diversity”, “rarefaction”, “inverse/inversion”, “branch frequency”, “tree shape”, “spectrum”, and “non-isomorphic”. The bounded search did not locate an exact published duplicate of the three combined inverse/measurement/topology statements. This is not a novelty certificate or a claim to have exhausted later literature.

## Mathematical audit

1. **Empty snips:** rooted coefficients include only nonempty distal sides; unrooted coefficients include only proper nonempty splits. Unused reference length is never recovered. `F_N` is the observed span.
2. **Balanced splits:** smaller-side coefficients count each edge once. High-depth recovery uses the total for the last coefficient, avoiding an incorrect missing/doubled factor when `N=2h`.
3. **Actual probability space:** `sampleMean` averages actual `powersetCard` subsets. Avoidance counts are proved by the equality between a filtered powerset and the powerset of a set difference; covariance is never discarded or assumed absent.
4. **Decoder:** the binomial transform has unit diagonal and zero entries below it. Both injectivity and the recursive elimination procedure are proved. The top unrooted deficits have the analogous triangular form.
5. **Measurement lower bound:** the dimension argument is strengthened from a signed nullspace witness to two strictly positive vectors by a common translation. Nested cuts on a fixed path realize both as bona fide marked-tree lengths. The claim concerns a fixed selection of depths.
6. **Topology:** the nine-leaf pair has identical complete branch-size multisets but different cherry counts inside its unique five-leaf subtree. The invariant survives all root-with-leaf extensions. Nonisomorphism is rooted; no additional unrooted nonisomorphism claim is made.
7. **Tree-to-sampling bridge:** `Shape.cutList` gives explicit descendant leaf sets using consecutive intervals. `cutList_subset` verifies population containment; `cutList_sizes` derives their size multiset; the two `*_is_sampleMean` results then identify spectral means with actual subset averages. `growing_actual_ambiguity` applies this bridge to the uniform family.

## Exact paper–Lean correspondence

| Numbered result | Definition/assumption boundary | Lean targets |
| --- | --- | --- |
| Proposition 1 | finite `U`, actual uniform subsets, arbitrary finite cut sets; `m>0` for unrooted subtraction formula | `expected_rooted`, `expected_unrooted` |
| Proposition 2 | active cuts; arbitrary bound on smaller split count for unrooted aggregation | `rooted_sample_spectrum`, `unrooted_sample_spectrum` |
| Theorem 3 | real coefficient vector of arbitrary finite length | `recover_transform`, `transform_injective` |
| Theorem 4 | known common population size; empty-depth mean is zero | `rooted_curve_equivalence`, `recover_rooted_curve` |
| Theorem 5 | `N>0`, `2h≤N`; coefficients indexed by `a=c+1` | `unrooted_deficit_step`, `unrooted_tail_equivalence`, `unrooted_curve_equivalence` |
| Theorem 6 | `M<h`; arbitrary fixed observation depths; actual-path corollary assumes valid sample depths | `positive_linear_collision`, `insufficient_depths`, `marked_path_curve`, `marked_path_collision` |
| Theorem 7 | arbitrary nonnegative `k` gives `9+k` leaves; unit edge lengths; rooted unordered shape isomorphism | `Shape.cutList_sizes`, `Shape.rootedMean_is_sampleMean`, `Shape.unrootedMean_is_sampleMean`, `Shape.growing_ambiguity`, `Shape.growing_actual_ambiguity` |

Helper lemmas prove inactive/sampling identities, the triangular steps, and shape invariants. The source model uses distinguishable marks, so repeated biological observations at the same point remain separate possible selections.

The algorithm operation counts describe the concrete arithmetic loops, not a verified machine-time model. The Python programs are not extracted from Lean. Empirical checks and the small-tree search are explicitly computational evidence; they are not disguised as universal proofs or as a formally proved minimum.

## Verification ledger

- Completed: mathematical derivations, proof-source cross-review, cited source and Mathlib API inspection, 2,117 independent exact comparisons, 20 literal target signatures, copied-definition equality, admission/custom-axiom scan, metadata-schema validation, and PDF rendering/inspection.
- Not run: Lean elaboration, kernel verification, executing `Audit.lean`, Comparator, NanoDa, or Palomar submission/acceptance.
- The only theorem placeholders are the intentional Challenge statements.
- Pin: Lean/Mathlib `v4.37.0-rc1`, with the reference-layout dependency manifest. The inspected Mathlib source revision agrees with the pinned manifest.

The generated audit traverses all imported proof-library declarations, not only selected theorem headers, and rejects axioms other than `propext`, `Classical.choice`, and `Quot.sound`. It must be executed during later compilation before making any kernel-validation claim.

## Remaining questions

The original broad sensitivity direction is not marked solved. This package closes the exact information-retention problem for complete mean curves and the optimal fixed-depth count for arbitrary positive spectra. It leaves variance/mean joint identifiability, uncertainty about the reference and biological population, stable inversion of approximate curves, and a rank classification for every restricted-depth design. Odd-depth redundancy suggests a useful next direction but is not developed or claimed as a new theorem here.
