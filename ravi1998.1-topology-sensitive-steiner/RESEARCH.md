# Repository and literature audit

**Audit date:** 2026-11-29 (America/Chicago).

**Selected question:** `ravi1998.1`.

**Base revision:** `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

**Decision:** pursue a partial topology-dependent analysis; do not claim that the entire arbitrary-tree question is solved.

## Exact target

The catalogue row asks:

> Analyze the performance ratio of the Steiner-labeling approximation algorithm for tree alignment on arbitrary trees, beyond regular d-ary trees.

It points to Ravi and Kececioglu (1998), Section 4, p. 365, [DOI](https://doi.org/10.1016/S0166-218X(98)00079-1). This is the sum-of-edge-cost tree-alignment question. The bottleneck objective and the separate budget-three question are different targets.

## Prior repository work

Before implementation, the coordinated audit searched the repository's open, closed, and merged pull requests, fetched remote branch heads, inventoried root directories across 310 fetched references, and searched relevant question identifiers and approximation terminology in the branch contents. The inventory contained 535 distinct root-directory names. No `ravi1998.1` result directory or PR was found in that snapshot.

The important nearby prior package is [PR #52](https://github.com/vltanh/phylogenetics-open-questions/pull/52), `ravi1998.2-small-subset-median-barrier`, on `research/hardness-fourth-batch-20261129`. Its `ATTEMPTS.md` says that the earlier track considered both arbitrary-tree questions. Reading the actual directory showed a substantive small-subset median obstruction for `.2`, including stars and arbitrary fixed subset limits. The reference to `.1` was a screening note, with no topology-weighted approximation theorem, coefficient recurrence, or nonregular-degree analysis. We retained this distinction explicitly rather than hiding the earlier mention.

That prior `.2` construction explains a limitation relevant here: a small budget cannot be expected to give an unrestricted improvement below two merely by including small-subset medians. We do not repackage its result. Our theorem assumes that the budget accommodates the children of every node in the selected rooting and addresses the original algorithm's behavior in that regime.

Other long-standing alignment questions already having result directories or substantive PR attempts were excluded during coordinated screening, including `pevzner1992.2`, `waterman1984.1`, `gusfield1993.1`, and `ravi1998.2`. No repository files outside this question's directory are changed by this package.

This search is a dated exclusion audit, not a claim that no private, unindexed, or future work exists.

## Primary literature and effect on the claim

| Source | What was checked | Consequence |
| --- | --- | --- |
| Ravi–Kececioglu, *Approximation algorithms for multiple sequence alignment under a fixed evolutionary tree*, Discrete Applied Mathematics 88 (1998), 355–366, [DOI](https://doi.org/10.1016/S0166-218X(98)00079-1), [author manuscript](https://www2.cs.arizona.edu/~kece/Research/papers/RK98.ps) | Two-phase `S(p)` definition; exact median of every small leaf-occurrence subset; leaf choice for subsets of size below three; regular-tree theorem; Section 4 question | The candidate algorithm and regular factor are existing results. Our construction must use true subsets, not repeated occurrences or weighted medians. |
| Wang–Jiang–Lawler, *Approximation Algorithms for Tree Alignment with a Given Phylogeny*, Algorithmica 16 (1996), 302–315, [author PDF](https://www.cs.cityu.edu.hk/~lwang/research/alg96.pdf), [DOI](https://doi.org/10.1007/BF01955679) | Lemma 1 and Theorem 3 give the finite-leaf bound `2(1−1/k)`; lifted labelings use input leaf labels | The relevant existing baseline is stronger than a bare factor two. Every source candidate pool includes the leaf labels, so this bound must be retained. It is external background, not a new theorem here. |
| Wang–Gusfield, *Improved approximation algorithms for tree alignment*, Journal of Algorithms 25 (1997), 255–273, [DOI](https://doi.org/10.1006/jagm.1997.0882) | Improved approximation schemes and comparison with the regular-tree source algorithm | We do not claim a new PTAS or that our certificate supersedes specialized binary-tree results. |
| Wang–Jiang–Gusfield, *A more efficient approximation scheme for tree alignment*, SIAM Journal on Computing 30 (2000), 283–299, [DOI](https://doi.org/10.1137/S0097539796313507) | Improved partition/component scheme and its size-dependent ratios | Better algorithms and small-component guarantees already exist. They are not silently identified with our specific local sampling construction. |
| Lancia–Ravi, *GESTALT: Genomic Steiner alignments*, CPM 1999, 101–114, [author PDF](https://www.contrib.andrew.cmu.edu/~ravi/gestalt.pdf), [DOI](https://doi.org/10.1007/3-540-48452-3_8) | Implementation of the small-subset candidate approach, triple restriction, heuristic medians, sampled triples and final improvement | Neither the source algorithm nor its practical implementation is new. Our exact theorem requires the full specified candidate set and exact medians; it does not automatically apply to those heuristic substitutions. |

The Wang–Jiang–Lawler DOI is given in its publisher-linked `10.1007/BF01955679` form. Crossref also indexes the same title and pages under `10.1007/s004539900051`; this package consistently uses the former to match the primary bibliographic record.

## Search coverage and novelty judgment

The searches included the original title, both authors with approximation/tree-alignment terms, the exact phrase “Steiner labeling” with “arbitrary trees”, “tree alignment” with “nonregular”, and GESTALT with the regular/nonregular distinction. Both search engines were used, followed by primary-paper inspection. Author-hosted papers and publisher records supported the technical statements; unrelated graph-labeling hits and secondary snippets were not used as proof evidence.

The searches located the original regular-tree analysis, lifted-tree bounds, later component approximation schemes, and the GESTALT implementation. They did **not** locate the explicit arbitrary-branching coefficient recurrence proved here. That is a bounded novelty judgment, not a certified priority claim. In particular, expert review may identify an equivalent statement or a sharper existing analysis.

Known results are stated in the paper and should be stated in the PR: `(d+1)/(d−1)` on regular trees is due to Ravi–Kececioglu, and `2(1−1/k)` is due to Wang–Jiang–Lawler. The new claim is the weighted recurrence, its nonregular degree-range extension, finite path certificate, and compatible-root certificate computation for the **same** source candidate optimization.

## Selection and strengthening decisions

The selected question is old, directly theoretical, and amenable to a complete finite sampling proof. A straightforward restatement of the regular-tree constant would have added little. The retained strengthening therefore keeps the entire topology-weighted reference-cost inequality, rather than only a minimum-degree ratio; works for all fixed median ties and repeated sequence values; gives an actual candidate witness; exempts the root from the lower-degree condition; proves the finite-depth equality; and removes the artificial root on the original edge.

We also retained cases where the new certificate loses to the known finite-leaf bound. This prevents a misleading improvement claim based on comparison only with two. The certificate search needs no repeated candidate optimization because all eligible rootings share the same leaf-subset candidate set and minimum.

The budget restriction remains substantive. We did not extrapolate the proof beyond it, assume a better-than-two result as a premise, or reinterpret the source algorithm to permit weighted medians. Nonuniform representative choices and joint-root certificates are reasonable future directions; no result about them is asserted here.
