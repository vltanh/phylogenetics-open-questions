# ILS research: second batch

This batch continues after PR #13 and selects different questions that were open and unclaimed at main commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`. Active research PRs were checked to avoid duplicating their primary questions. Work proceeds in parallel.

| Priority | Question | Direction | Current scope |
| --- | --- | --- | --- |
| 1 | `allman2011-clades.1` (2011) | Clade recovery for exchangeable multiple-merger models | Legal merger histories, genuine clade counts, arbitrary taxa, and a strict triple-gap criterion; continuous-time embedding stated separately. |
| 2 | `gorecki2012-deep.1` (2012) | Reconcile both an unrooted gene tree and an unrooted species tree | Steiner-hull characterization and a near-linear algorithm; the requested linear bound remains a separate question. |
| 3 | `heled2012.1` (2012) | Average sequence dissimilarity for birth–death species trees | Exact all-n supercritical and critical formulas under the uniform stem-origin prior, plus extinction monotonicity. |

The directories follow the Fischer–Pott reference layout. Their final READMEs and CI results specify exactly which claims are kernel-checked. This initial commit is a research/verification checkpoint, not a declaration that every original question has been settled.

## Parked attempt: complete-taxon MDC hardness

`zhang2011.1` asks for NP-hardness when all gene trees contain the same taxa. A direct completion of the usual restricted-taxon reduction did not yield a valid reduction. A useful obstruction emerged: the average cost over the twelve caterpillar quartet candidates minus the average over the three balanced candidates is positive for every nonzero nonnegative weighted multiset of complete quartet genes, whereas a single trimmed rooted-triple cost has zero difference. Consequently that trimmed cost cannot be represented on all fifteen candidates by a positive scaling plus a candidate-independent offset using such complete genes. A reduction would need restricted candidate trees or compensating gadgets. This is a computational research checkpoint, not a solution of the hardness question or a claim of a new published theorem.

A later paper appears to answer the separate approximation question `zhang2011.2` for incomplete-taxon MDC through logarithmic inapproximability. The original hardness theorem and exact model require source-level review before any catalogue status is changed; this batch does not claim that result as new.

## Verification principles

- Reconstruct literal phylogenetic or stochastic quantities, rather than assuming a desired score inequality.
- Credit established tree distributions and model equivalences as background.
- Keep the paper's theorem hypotheses identical to the Lean statements.
- Keep numerical experiments and algorithm implementation checks distinct from kernel proofs.
- Preserve the remaining open cases explicitly and move on when a route lacks a complete argument.
