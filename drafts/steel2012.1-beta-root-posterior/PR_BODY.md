## Status: Partial

Adds one directory for `steel2012.1`, Steel's 2012 question about inference of the original root edge under Aldous beta-splitting.

### Result

An exact algorithm computes every conditional root-edge posterior for every finite `beta > -2` and every labelled unrooted binary input tree, in O(n) arithmetic operations and O(n) space. It also returns the best conditional exact-recovery probability and smallest-cardinality posterior coverage sets. The mathematical certificates cover the scalar transition at `beta = -3/2`, a global optimum from supplied centroid component counts, PDA uniformity, and an explicit improving move at an internal root below the threshold.

The original question remains Partial: general unconditional/large-n accuracy, bounded-radius approximate location, parameter/topology uncertainty, and endpoint models are not settled here. The paper's numbered statements match the literal tree/candidate and component-count Lean statements; a stronger graph-level all-maximizer converse is not claimed.

### Literature and repository audit

The Yule special case is already studied by Steel–McKenzie (2001). Steel (2012) proves PDA root invariance. McCullagh–Pitman–Winkel (2008), Proposition 4/equations (8)–(9), already supplies the Gibbs telescope, and equation (12) implies the normalizer recurrence. These are explicitly credited as known, not claimed new. The proposed contribution is the all-edge beta posterior application and parameter-dependent certificates.

A primary-source search and a repository audit over current main, 308 fetched remote refs, full path history and all-state PR search found no prior attempt for this question. The bounded novelty assessment and exact sources are in `SOURCES.md`.

### Deliverables and verification

- Six-page draft paper, exact rational CLI, independent checker.
- Matching source-reviewed Lean draft; 30 independent Palomar Challenge/Solution targets, Comparator config, audit file, pinned dependencies and schema-validated v0.4 metadata.
- Prepared reproducible submission archive and checksums.
- Exact checks passed 6,414 graph–parameter pairs, 68,778 root likelihood comparisons and 474 normalizer comparisons through n = 80.
- Independent mathematical/source review; byte synchronization and admission scan pass.

Lean compilation/kernel checking, executed axiom audit, Comparator/NanoDa and external Palomar submission were **not run**. The draft was reviewed at the source level, with compilation skipped as permitted by the requested workflow.
