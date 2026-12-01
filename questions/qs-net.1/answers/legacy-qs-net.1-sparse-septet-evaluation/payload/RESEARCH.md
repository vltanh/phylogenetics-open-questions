# Selection, source audit, and remaining work

**Overall status: Partial.** The claimed results concern exact sparse septet evaluation
and a complete certificate characterization for positive full splits. A faster dense
full reconstruction bound has not been obtained. The circular-input runtime route
below is a research checkpoint and is not a claimed theorem.

## Selection

- Catalogue question: `qs-net.1`, Tan et al. (2019), *QS-Net: Reconstructing Phylogenetic Networks Based on Quartet and Sextet*, [DOI](https://doi.org/10.3389/fgene.2019.00607).
- Exact requested direction: accelerate costly `3|4` split computation. The source's conclusion identifies this as the main practical bottleneck.
- Repository screening on 29 November 2026: an all-state PR search for `"qs-net"` returned no result. The main catalogue had no linked draft. This checks prior project work, not universal novelty.
- Targeted searches for QS-Net with split/algorithm/speed terms, using both available web-search engines, found the original paper and implementation but no later primary paper giving this sparse septet algorithm. Historical priority remains open to expert review.
- We selected exact sparse evaluation because it gives a useful algorithm for arbitrary nonnegative sextet tables and does not require resolving network identifiability.

## What is established

The implementation reports all positive weights specified by the published septet formula, once each, without building a dense seven-taxon table. Missing records mean exact zero. If `s` six-taxon supports contain nonzero sextets, there are exactly `s(n−6)` candidate-generation visits and at most that many distinct seven-supports to evaluate. Canonical least-support ownership avoids retaining a set of already processed seven-supports.

The expected operation bound is O(n+s+s(n−6)) for a nonzero sparse input dictionary, or O(n+m+s(n−6)) if `m` raw records include explicit zeros or repetitions. Working storage is O(n+s), excluding streamed output. Hashing is the sole expected-time component; balanced dictionaries give a logarithmic lookup factor. Integer/rational arithmetic is exact, and its bit cost is not treated as constant by an additional bit-complexity claim.

Constant positive sextet weights give positive weights for all `35*C(n,7)` septets. Thus the dense output barrier is real, and the result is a sparse-stage improvement rather than a new worst-case bound for the complete QS-Net pipeline.

The four-edge star family has septet weight half the sum of the two smallest incident weights. This includes an explicit three-column DNA witness with normalized target weight `1/6` despite every initial six-taxon sextet having weight zero.

### Full-stage strengthening, 29 November 2026

For an arbitrary nonnegative rational septet table `F(T,D)`, define
`H(T,E)=min_{D⊆E, |D|=4}F(T,D)`. The source's 4|4 formula is the minimum of the
eight differences `F(C\{x},D)−H(C\{x},D∪{x})` and their opposite-side versions.
The full balanced weight is the minimum over all 4|4 restrictions. Flattening
these minima yields exactly the finite set of differences in `FullDefs.lean`.

If `A|B` has positive full weight, choose any triple `T⊆A` and a quadruple `D⊆B`
minimizing `F(T,D)` on `B`. Then

`A = T ∪ {x∈U\(T∪D): H(T,D∪{x}) < F(T,D)}`.

For an `A` taxon, positivity of the corresponding 4|4 restriction makes the
inequality strict. For a `B` taxon, the minimizing property of `D` prevents it.
The certificate entry is itself positive. Fixing an anchor `r∈A` gives at most
`C(n−1,2)*C(n−3,4)` certificates, hence that many positive balanced full splits.
The sharper bound is the number `P` of positive anchored septets. No statistical
model, circularity assumption, or consistency claim is needed.

`code/reconstruct_full.py` combines the sparse septet initializer with this decoder,
deduplicates candidates, and evaluates the actual full weight before accepting
them. It separately enumerates all 3-sided full splits. Thus it returns every
positive full split with at least three taxa on each side, for `n≥7`.
The separate 1-sided and 2-sided formulas are outside this executable. Its
decoding and verification probe bounds are `5nP` and `48*C(n,4)^2*P`; the
resulting dense O(n^14) bound is explicitly **not** a dense speedup.

The full-stage executable agrees with an independent direct eight-difference
oracle on three targeted nine-taxon fixtures: a planted balanced split with
arbitrary rational perturbations (42 positive full outputs, one balanced), a
constant table (84 positive triple-sided outputs, no balanced outputs), and the
zero table. Reversing the input order changes the anchor and leaves the output
unchanged. The original DNA witness runs through the integrated executable and
returns the single target split with weight 1/6.

`Full.lean` proves the decoder, existence of positive certificates, the actual
certificate-pool characterization, the output cardinality bounds, and finite
probe envelopes. It has been independently reviewed as source but not compiled.
The executable implements the mathematical minima in exact arithmetic; the
C++ program's fixed-precision arithmetic and numeric sentinels are not modeled.

A further targeted search covered split decomposition/isolation-index work and
[Quartet-Net (Yang et al., 2013)](https://academic.oup.com/mbe/article/30/5/1206/999383).
Those are genuine predecessors for min-based split reconstruction. No directly
matching anchored triple/quadruple decoder for the QS-Net formulas was found.
The generic use of a minimizing witness is elementary; novelty is claimed only
for the explicit QS-Net characterization and complete implementation, subject
to broader expert literature review.

## Primary-source audit

The original formula is Equation (2), using Equation (1)'s seven-term alternating sum. Every within-side permutation is allowed. Our generator evaluates 144 label orders and deduplicates their coefficient rows to 72.

The released source was inspected at commit:

`d121ba9cea8105caed4bd0836ec23f8347935646`

Relevant original files:

- [`MinSeptet.cpp`](https://github.com/Tmyiri/QS-Net/blob/d121ba9cea8105caed4bd0836ec23f8347935646/cpp/MinSeptet.cpp): the 72 seven-term rows, followed by multiplication by one half and zero clipping.
- [`GenerateSeptet.cpp`](https://github.com/Tmyiri/QS-Net/blob/d121ba9cea8105caed4bd0836ec23f8347935646/cpp/GenerateSeptet.cpp): allocates `35*Binom(n,7)` records and calculates every septet.
- [`CalWeiMin.cpp`](https://github.com/Tmyiri/QS-Net/blob/d121ba9cea8105caed4bd0836ec23f8347935646/cpp/CalWeiMin.cpp): queries those records in later split formulas.
- [`ExpandAlignmentMin.cpp`](https://github.com/Tmyiri/QS-Net/blob/d121ba9cea8105caed4bd0836ec23f8347935646/cpp/ExpandAlignmentMin.cpp): initializes from the first seven-taxon table, makes eight-taxon extensions, then prunes.

All 72 original coefficient rows match the generated set, with no missing or additional row. The original UTF-8 `MinSeptet.cpp` has 26,361 bytes and SHA-256:

`fb599c2fb9b40747255aaa250289d2f8d5e8e7348d91f343814bef77dd0ab716`

The canonical generated coefficient-row JSON has SHA-256:

`34e7aaf084decd3b1d2b09debd1215df152c5087691400f5185185c17ae235a1`

The source program itself was not compiled or run in this investigation. Equation-level and source-level replay are separate from a full-program failure claim.

## Corrected and rejected interpretations

1. **Rejected a false implementation-bug claim.** The zero-sextet DNA witness initially suggested the released program might prune away a positive septet. Inspection showed that the released program begins at seven taxa and avoids the paper's literal six-taxon initialization. The manuscript states this distinction explicitly.
2. **No general sub-septic dense claim.** All septets can be positive, so explicit dense output costs Ω(n^7). We did not try to conceal output cost with an on-demand oracle.
3. **No improved dense full QS-Net complexity claim.** The larger-split formulas now have a complete polynomial certificate characterization, but the supplied O(n^14) candidate algorithm is not a dense speedup. Alignment preprocessing and the separate 1-sided/2-sided outputs remain outside its guarantee.
4. **No monotonicity premise.** Sparse omission is justified by all relevant local sextets being zero, not by a single zero sextet. The latter implication is false for the source's empirical DNA formula.
5. **No compiled-proof claim.** The Lean sources are reviewed drafts. Kernel checking, Comparator and NanoDa remain to be run.
6. **Rejected an exponential full-output argument.** Constant sextet weights give constant septet weights, but the full 4|4 formula subtracts the same constant and gives zero. More generally, the new certificate bound rules out exponentially many positive balanced full splits under these formulas.

## Verification and formal boundary

The retained exact checks include 6,300 comparisons against an independent literal 144-order evaluator, 256 star-family cases, 1,575 dense positive outputs, 726 generation visits and 144 uniquely owned candidate supports, input-order invariance, empty inputs and the DNA witness. The coordinating agent separately checked the DNA example and performed 3,150 additional literal comparisons. A separate agent reviewed mathematical and Lean source correspondence.

The Lean model includes literal unordered split keys and their supports, the published local formula, finite label-order enumeration, actual one-taxon support generation, unique ownership, unique extension taxon, visit/probe bounds, dense-output counts, the star formula and positivity criterion, and explicit DNA columns. Standard dictionary and memory accounting are stated at paper level; no claim to formalize Python's execution semantics is made.

## Circular-input runtime route: checkpoint only

This route was paused to preserve throughput. **No Ω(n^11) theorem is asserted
in the manuscript or Lean target set.** The exact local checks below are retained
so another tranche can resume without repeating discovery.

Candidate input: on a cyclic order of `n` taxa, include one binary DNA column
for each distinct circular interval split. There are `C(n,2)` columns, hence
O(n^3) alignment characters. A constant-column padding to a power-of-two length
would make normalized weights dyadic, but an asymptotic floating-point program
claim would still require a separate machine model.

The following finite ingredients were checked reproducibly by
`python checks/circular_checkpoint.py`:

- On every one of 128 binary columns and all 144 seven-taxon orders, the
  alternating seven-term expression equals twice the actual 3|4 support
  indicator: 18,432 exact basis checks.
- For each of the 56 triples `T` on eight ordered positions, among the four-subsets
  of its five-element complement `E`, there is one `D` displaying exactly the same
  28 circular splits as `T|E`. A concrete witness for every triple is stored in
  `checks/circular_checkpoint_results.json`.
- All 37 linearly convex Boolean patterns on eight positions are constant, a
  canonical circular interval, or the complement of one. This is the finite
  classification needed after a monotone restriction of a global interval.

The intended argument is that the uniform four-subset witness makes `H` equal
to actual column-support count on every circular 3|5 restriction. Binary partition
additivity would then make each 4|4 difference equal actual support count.
Every positive circular full split would therefore have positive local restrictions,
and its positive prefixes would survive the released expansion.

Conditional on those links, at stage `k` the positive balanced circular splits
alone contribute

`(k/2) * Σ_{a=4}^{k−4} C(a,4) C(k−a,4) = (k/2)*C(k+1,9)`

calls to `MinWei44` from the exhaustive `MinWeimn` loops. Across stages 9 through
`n`, the proposed lower count is

`4*C(n+2,10) + 5*C(n+2,11) − 4 = Θ(n^11)`.

The source really does recompute all 4|4 restrictions for each positive extension
at every stage; there is no cache of previous full minima. Final threshold
filtering occurs after expansion. This would correct the paper's stated O(n^10)
bound for the literal exact-control-flow implementation, not prove a lower bound
for every QS-Net algorithm.

Missing links before upgrading this route to a claimed result:

1. A formal arbitrary-taxon relabeling/restriction bridge from the explicit
   interval-column alignment to the weighted eight-position circular model.
2. The weighted linear extension of the finite binary seven-term identity and
   the minimum/support-count identities, including all required nonnegativity.
3. A source-faithful induction proving that each relevant positive prefix enters
   the active list and is evaluated at the next stage.
4. The arbitrary-`n` combinatorial counting and summation proof, with an explicit
   arithmetic/control-flow cost model and no floating-point asymptotic shortcut.
5. Paper/Lean statements proving all these links, independently reviewed together.

Exploratory exact checks on the complete circular-column family also agreed with
actual support counts for all 1,289 balanced full splits for n=8..11. These finite
examples motivated the route; they do not discharge the five missing links.

## Remaining work

- Elaborate and kernel-check the pinned Lean drafts; run the supplied Palomar Comparator.
- Integrate the sparse table into the original C++ pipeline and compare complete outputs with its dense implementation.
- Reduce the certificate-verification cost or exploit the polynomial output bound
  to obtain a stronger full-stage algorithm.
- Resume the conditional circular-input runtime route only with enough time to
  close all listed mathematical and formal bridges.
- Benchmark realistic sparse sextet inputs to determine when the smaller support set yields a practical gain.
- Obtain independent mathematical review and a broader historical-priority assessment.
