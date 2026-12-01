# Status

**Catalogue question:** `matsen2008.1`

**Status:** Partial

**Scoped result:** Claimed; independent mathematical/source review, uncompiled Lean draft

**Audit date:** November 29, 2026

## Established in the draft

For arbitrary finite mixtures on the three CFN quartets with common pendant band `[a,b]` and internal band `[lo,c]`, assuming `0<a<b<1` and `0<lo≤c<1`:

1. The three topology mixture sets meet exactly when `4ab≤c(a+b)²`.
2. At equality their intersection is one explicit distribution. Every positive component has internal fidelity `c` and complementary endpoints in each cherry. The four allowed aggregate masses are uniquely `1/4`.
3. Strict inequality gives an explicit full seven-dimensional common box and sixteen-component representations on each topology, with positive weights throughout that box.
4. If also `lo<c`, an explicit inward step gives the same result with component fidelities strictly inside the original intervals.
5. An exact rational program generates and verifies these certificates.

The Python checks and the source-reviewed Lean proofs concern the same finite CFN parameterization. All seven numbered mathematical results have corresponding Lean declarations. Fourteen selected target signatures are identical between the library, Challenge and Solution.

## Already answered in literature

The existence of finite-positive-length mixture mimicry is not new. Restricted-edge pairwise linear separation was already studied by Štefankovič–Vigoda (2007, Sections 6.2–6.3). Mossel–Roch (2012) gives generic identifiability in a distinct random-label large-tree regime. These results are credited in the paper and [research audit](RESEARCH.md).

## Remaining open

This package does not classify arbitrary unequal pendant bands, arbitrary numbers of taxa, the minimal number of classes across the whole common neighborhood, or probabilities/volume fractions under a specified random-tree or random-parameter law. It does not assert identifiability merely from the absence of *three-way* intersection: two of the topology sets can still intersect. The degenerate equal-endpoint case `a=b` is outside the hypotheses.

No Lean compilation or kernel verification, executed axiom audit, Comparator/NanoDa run, human mathematical review, priority certification, or Palomar submission/acceptance is claimed. Potential elaboration errors remain possible. The proof library and Solution are admission-free by a static source scan; that scan is not a kernel check.
