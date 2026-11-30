# Species-tree theory: third research batch

This batch continues the work in [PR 34](https://github.com/vltanh/phylogenetics-open-questions/pull/34)
with different catalogue questions. Three agents worked on separate problems,
with shared arithmetic support and independent source/mathematical review.
The working base is main at `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Selection

| Priority | Question | Why this track |
| --- | --- | --- |
| 1 | `steel2008.2` | An explicit long-standing consistency-threshold question, with a route to an arbitrary-size negative result for a standard error metric. |
| 2 | `sdm.3` | An older request for better linear constraints, with consequences for a practical distance-combination method. Exact sparse-panel ambiguities can be characterized and removed. |
| 3 | `allman2013.3` | A precise boundary between clade summaries and generalized STAR, together with a usable reconstruction procedure. |

The open PR inventory was checked before selection. In particular, this batch
does not repeat the triplet consensus and confidence-weighted quartet work in
PR 34, the sampling-balanced STAR and clade uncertainty packages in PR 36,
or the MDC/greedy-anomaly work in PR 35.

The source catalogue and reference layout now live at repository root; the
older `random-notes/` prefix in the task refers to that layout. Each completed
question has its own directory following
`drafts/fischer2025-perfect.3-fixing-taxon-extremum`.

## Research results and boundaries

### RF error and MRP

The construction compares a caterpillar with a single NNI neighbor having
one extra cherry. Under uniform input, the expected MRP advantage of the
neighbor grows at least as a constant times the square root of the taxon
count. Around a caterpillar, the RF exponential tilt is controlled by an
exact positive-composition formula for shared splits. For every fixed finite
inverse temperature, sufficiently large examples retain the wrong-tree
advantage. The finite-size inequality is explicit.

The formal development starts with the actual binary Fitch-state table and
its generating polynomials. Finite double-factorial moments replace analytic
integrals. The graph interpretation uses the standard count of binary
refinements with specified splits; iid asymptotic exclusion uses the standard
law of large numbers. The manuscript identifies these external representation
and probability facts. Other error metrics are a separate question.

An independent six-taxon enumeration gives total MRP scores 627 for the
caterpillar and 621 for the three-cherry tree, over all 105 binary input
topologies. The resulting difference is 2/35. The original paper's appendix
names the opposite direction and a different value; this discrepancy does
not invalidate its existence-of-inconsistency conclusion. The draft records
the discrepancy with a reproducible check.

### Sparse SDM constraints

The exact SDM model has a separate offset for every gene–taxon incidence.
For a hub and r overlapping spokes, all pairwise distances can be observed
and all matrices can be exact restrictions of one positive binary-tree
metric, yet the normalized zero-residual solution has r−1 free directions.
Positive least-squares weights do not remove this kernel. The same offset translations preserve the original weighted-variance objective for arbitrary, including noisy, source matrices. An explicit set
of r−1 satellite-balance constraints removes it, including arbitrary positive
gene rates. With the two satellites forming a cherry, nonzero kernel
directions give nonadditive supermatrices.

This is a complete characterization for the stated sparse-panel family,
not a classification of every missing-data pattern. The exact rate-ratio
and gauge formulas provide a practical calibration procedure on that family.

### Generalized STAR from clade summaries

Marginal clade probabilities determine generalized STAR distances for every
finite tree law exactly when the numbering is affine in depth. Necessity is
witnessed by two genuine three-tree profiles with identical clade marginals;
grafting places the witness at every relevant depth. Ordinary STAR's clade
formula is credited to the source paper. Hinge moments give a precise
additional summary for nonlinear numberings. A four-taxon instance shows
that the lost information can change the UPGMA topology, not just lengths.

The theorem concerns arbitrary finite tree laws and empirical profiles. It
does not assert that two distinct MSC parameter points have identical clade
probabilities. Published MSC consistency and the original clade formula are
background, not new claims.

## Other routes and checkpoint

- The broad exact-parameter question `steel2008.1` is not claimed settled by
  the arbitrary-size RF obstruction. Exact finite-tree thresholds remain a
  separate direction.
- `sdm.1` has the direct published follow-up Criscuolo–Gascuel (2008),
  *Fast NJ-like algorithms to deal with incomplete distance matrices*.
  The main effort therefore moved to the constraint question.
- Work on STAR node-numbering efficiency has a relevant Degnan (2013)
  follow-up. The new package concentrates on the exact information boundary,
  rather than re-presenting finite-sample comparisons as new.
- A candidate arbitrary-size extension of `lafond2019.1` was developed and
  checked exactly through eight taxa. The
  [checkpoint](../checkpoints/lafond2019.1-extension/README.md)
  records the signed tree gadget, global construction, actual-profile
  checks, and remaining formalization/review work. It is not entered as a
  completed draft or a solved catalogue question.

## Verification policy

The requested Lean artifacts are **source-reviewed proof drafts**.
Compilation, kernel verification, the axiom printer, Comparator, and NanoDa
are not run in this batch. Intentional statement holes belong only in the
independent Challenge files. A lack of such holes in proof sources is a
source-integrity check, not evidence of kernel acceptance.

Each completed package includes a paper-to-declaration map, exact independent
checks, pinned Lean/Mathlib files, Challenge and Solution modules, Comparator
configuration, metadata, and a submission archive. The submission files are
prepared for review; no external Palomar submission or acceptance is claimed.
Detailed source checks, experimental counts, manuscript rendering, archive
hashes, and the remaining review boundary are recorded in the package files.

Publication priority and independent human review remain unconfirmed.

## Final validation record

| Package | Exact independent checks | Palomar targets |
| --- | --- | --- |
| RF–MRP | 11,463 literal input trees through eight taxa; every split count and RF moment coefficient; direct Fitch sums at six selected orders through 18 taxa | 13 |
| SDM | 2–8 spokes; full rational constraint ranks for 2–6 spokes; positive source trees, nonadditive metric outputs, and exact calibration; a nonproportional noisy objective fixed at 5/24 | 30 |
| Clade-summary STAR | 11,464 literal trees; 1,069 numbering-basis reconstructions; 253 embedded witnesses; exact information ranks and 40 weighted laws | 11 |

All 54 Challenge/Solution statement interfaces and all three v0.4 metadata files pass source-level checks. Each six-page manuscript was rendered and visually reviewed. Independent cross-review found no remaining known mathematical gap within the stated scope. This does not imply Lean elaboration or kernel acceptance. Each archive has a source manifest and was compared byte-for-byte with its package files.

The catalogue marks `steel2008.2` **claimed**, explicitly for standard RF error, and `sdm.3` and `allman2013.3` **partial**. All three draft entries use **ReviewDraft**, making the uncompiled status distinct from the repository's existing verified entries. The quartet construction remains a checkpoint, with no claim of a completed formal proof or Palomar package.
