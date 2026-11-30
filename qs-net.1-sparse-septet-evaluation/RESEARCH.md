# Selection, source audit, and remaining work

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
3. **No full QS-Net complexity claim.** Larger-split expansion, alignment preprocessing and complete-network reconstruction are not analyzed here.
4. **No monotonicity premise.** Sparse omission is justified by all relevant local sextets being zero, not by a single zero sextet. The latter implication is false for the source's empirical DNA formula.
5. **No compiled-proof claim.** The Lean sources are reviewed drafts. Kernel checking, Comparator and NanoDa remain to be run.

## Verification and formal boundary

The retained exact checks include 6,300 comparisons against an independent literal 144-order evaluator, 256 star-family cases, 1,575 dense positive outputs, 726 generation visits and 144 uniquely owned candidate supports, input-order invariance, empty inputs and the DNA witness. The coordinating agent separately checked the DNA example and performed 3,150 additional literal comparisons. A separate agent reviewed mathematical and Lean source correspondence.

The Lean model includes literal unordered split keys and their supports, the published local formula, finite label-order enumeration, actual one-taxon support generation, unique ownership, unique extension taxon, visit/probe bounds, dense-output counts, the star formula and positivity criterion, and explicit DNA columns. Standard dictionary and memory accounting are stated at paper level; no claim to formalize Python's execution semantics is made.

## Remaining work

- Elaborate and kernel-check the pinned Lean drafts; run the supplied Palomar Comparator.
- Integrate the sparse table into the original C++ pipeline and compare complete outputs with its dense implementation.
- Analyze or improve the later full-split phase separately.
- Benchmark realistic sparse sextet inputs to determine when the smaller support set yields a practical gain.
- Obtain independent mathematical review and a broader historical-priority assessment.
