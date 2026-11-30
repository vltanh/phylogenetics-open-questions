# ILS research: second batch

This batch continues after PR #13 and selects different questions that were open and unclaimed at main commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`. Active research PRs were checked to avoid duplicating their primary questions. Work proceeds in parallel.

| Priority | Question | Direction | Current scope |
| --- | --- | --- | --- |
| 1 | `allman2011-clades.1` (2011) | Clade recovery for exchangeable multiple-merger models | Legal merger histories, genuine clade counts, arbitrary taxa, and a strict triple-gap criterion; continuous-time embedding stated separately. |
| 2 | `gorecki2012-deep.1` (2012) | Reconcile both an unrooted gene tree and an unrooted species tree | Steiner-hull characterization and a near-linear algorithm; the requested linear bound remains a separate question. |
| 3 | `heled2012.1` (2012) | Average sequence dissimilarity for birth–death species trees | Exact all-n supercritical and critical formulas under the uniform stem-origin prior, plus strict extinction identifiability and exact quadrature enclosures. |

The three directories follow the Fischer–Pott reference layout and contain a paper/PDF, Lean library, independent checks, and Palomar Challenge/Solution/metadata package. All three catalogue entries are marked **partial**: the precise scope is established and the remaining original question is preserved. PR #25 contains the batch.

## Established results

- **Exchangeable clades:** legal finite partition mergers, delayed activation and unequal descendant blocks imply a clade-score gap at least the resolved mass, hence strict rooted-triple recovery when that mass is positive. The actual-subset Lambda pair rate equals the mass functional. A continuous-time MSC construction and its disintegration remain open in this package.
- **Unrooted reconciliation:** the minimum clade lineage count is the complementary gene-tree hull length minus twice its leaf count plus three. A single gene rooting attains all these minima; minimizing species-root hull scores attains the joint optimum. Sparse union semantics and an amortized bound are verified. The companion O(n log n) implementation passes exhaustive small-tree tests; complete Python refinement and the original O(n) target remain open.
- **Birth–death diversity:** exact all-n positive-integral formulas cover supercritical and critical rates under the improper uniform stem-origin prior. Strict extinction monotonicity identifies extinction with the other parameters fixed. Verified grid enclosures use exact rational beta cell masses and have width at most 3n/[4M(1+sN)] for M grid cells. The published ranked-age representation is the formal model boundary; subcritical priors, other conditioning and certified floating-point evaluation are not claimed.

Local Lean builds, axiom audits, Challenge fidelity checks and independent mathematical checks pass. The shared workflow performs fresh source builds and sandboxed Lean/NanoDa comparison. Final run links and outcomes are recorded in [PR #25](https://github.com/vltanh/phylogenetics-open-questions/pull/25).

## Parked attempt: complete-taxon MDC hardness

`zhang2011.1` asks for NP-hardness when all gene trees contain the same taxa. A direct completion of the usual restricted-taxon reduction did not yield a valid reduction. A useful obstruction emerged: the average cost over the twelve caterpillar quartet candidates minus the average over the three balanced candidates is positive for every nonzero nonnegative weighted multiset of complete quartet genes, whereas a single trimmed rooted-triple cost has zero difference. Consequently that trimmed cost cannot be represented on all fifteen candidates by a positive scaling plus a candidate-independent offset using such complete genes. A reduction would need restricted candidate trees or compensating gadgets. This is a computational research checkpoint, not a solution of the hardness question or a claim of a new published theorem.

A later paper appears to answer the separate approximation question `zhang2011.2` for incomplete-taxon MDC through logarithmic inapproximability. The original hardness theorem and exact model require source-level review before any catalogue status is changed; this batch does not claim that result as new.

## Verification principles

- Reconstruct literal phylogenetic or stochastic quantities, rather than assuming a desired score inequality.
- Credit established tree distributions and model equivalences as background.
- Keep the paper's theorem hypotheses identical to the Lean statements.
- Keep numerical experiments and algorithm implementation checks distinct from kernel proofs.
- Preserve the remaining open cases explicitly and move on when a route lacks a complete argument.
