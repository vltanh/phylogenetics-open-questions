# Selection and prior-work audit

Audit date: 29–30 November 2026. Base: `origin/main` at
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Selected question

`wicke2026.3`, category **Tree of blobs**, theoretical further work. The catalogue
transcribes Section 4, p. 31 of Wicke et al.,
[Consensus Methods for Trees of Blobs and Level-1 Phylogenetic Networks](https://doi.org/10.64898/2026.10.31.763369):
develop quartet/quarnet consensus from frequencies of induced four-taxon
relationships, potentially under structural constraints such as bounded level.

**Status: Partial.** We claim an exact algorithm and four-input hardness in a
single-blob class with fixed pendant subtrees and hybrid attachment. The original
question permits much broader candidate classes.

## Repository exclusion search

The team searched the current tree, all fetched origin branches, commit history
and pull-request records. Its cross-branch audit examined 308 refs and 1,429
distinct Markdown blobs, including selection ledgers rather than only directory
names. Terms included the four `wicke2026` theoretical IDs, the paper title,
quarnet/quartet consensus, component median, and Tree of blobs.

The older Tree-of-Blobs leads were screened first. Existing work covered the
B-quartet closure, correlated-inheritance identification, NANUQ contraction,
circular-order constraints and finite-sample barriers. They were excluded under
the user's instruction to avoid previously approached questions. A parallel
investigation handles metric edge lengths; this directory does not duplicate it.

| Candidate or related work | Audit finding and decision |
| --- | --- |
| `wicke2026.1` | The selection ledger on `origin/research/tinnik-3-rare-route-barrier` had considered a component-median obstruction and stopped for lack of the full preprint. Excluded conservatively. |
| `wicke2026.2` | No previous attempt found. Broad distance-based consensus overlaps the selected objective; no second package is made from the same result. |
| `wicke2026.3` | No prior package, ledger attempt or PR treatment found. Selected after the older untouched leads were exhausted or delegated. |
| `wicke2026.4` | No previous attempt found, but extending higher-level component compatibility lacked a sufficiently concrete bounded-time theorem. Parked. |
| [PR 30](https://github.com/vltanh/phylogenetics-open-questions/pull/30) | Strict-supernetwork consensus for `huson2010.6`; not an attempt at Wicke's quarnet-frequency question. |
| [PR 49](https://github.com/vltanh/phylogenetics-open-questions/pull/49) | Related anchored-quarnet compatibility via Betweenness. Credited; this work concerns the full all-taxon median objective, with a different reduction and a subset optimization algorithm. |

The audit searched deleted/other-branch material as well as main. For a fresh
audit, fetch the branch inventory and search the same question IDs and concepts
across `git for-each-ref`, `git log --all` and each unique Markdown blob. No
claim is made about private, unfetched or subsequently created work.

## Literature and author-source search

Queries included the exact question/paper title, `quarnet consensus`, `quarnet
median complexity`, `level-1 network quartet distance median`, `cyclic order
consensus dynamic programming`, and `Kemeny four rankings NP complete`. Primary
sources were used to distinguish established facts from this proposed result.

| Source | What is already known; implication |
| --- | --- |
| [Wicke et al. (2026), DOI](https://doi.org/10.64898/2026.10.31.763369), [abstract](https://sciety.org/articles/activity/10.64898/2026.10.31.763369), [author publication page](https://pages.stat.wisc.edu/~ane/publis.html) | The authors develop consensus of blob trees and level-1 networks and pose the selected extension. Full preprint retrieval was unsuccessful; only the catalogue transcription, abstract and author links were available. No uninspected technical claim is attributed to it. |
| [NetworkConsensus](https://github.com/HectorBanos/NetworkConsensus), [PhyloSummaries.jl](https://github.com/JuliaPhylo/PhyloSummaries.jl) | Author software relevant to component consensus. No theorem settling the selected exact quarnet median problem was found. |
| [Holtgrefe et al., Squirrel (2025)](https://pmc.ncbi.nlm.nih.gov/articles/PMC11979102/) | Gives the triangle-free quarnet restriction convention, weighted consistency objective and reconstruction methods. The objective and four-leaved normal forms are background; they do not themselves give the stated constrained median optimum or four-input reduction. |
| [Huber, van Iersel, Jones, Moulton, Veenema-Nipius (2025)](https://doi.org/10.1007/s11538-025-01510-5), [author repository](https://ueaeprints.uea.ac.uk/id/eprint/99242/) | Establishes quarnet reconstruction/identifiability results. Determination from compatible observations is distinct from minimizing disagreement among conflicting profiles. |
| [Dwork, Kumar, Naor, Sivakumar (2001)](https://www.wisdom.weizmann.ac.il/~naor/PAPERS/rank_www10.html) | Theorem 11 and Appendix B prove Kemeny NP-completeness for even numbers of complete rankings at least four. We use exactly four; this is an external source theorem, not a new result. |

No searched source answered the exact scoped question. Search is evidence of
novelty, not a guarantee. In particular, the inaccessible full Wicke preprint is
an explicit limitation for publication review.

## Progress and stopping boundary

The successful route combined a middle/second-position subset dynamic program
with an actual-taxon clone reduction. An initial concern that the anchor had to
remain adjacent to the hybrid was removed by the explicit unfolding argument;
candidate orders are unrestricted within the stated gall scaffold. The reduction
also controls every non-anchor quartet, rather than silently replacing the full
distance with an anchored surrogate.

Extending this to several blobs looks plausible: a quartet with four distinct
incident directions should have a unique responsible blob. Its canonical
decomposition and compatibility with triangle suppression have not been proved
here. That extension is parked instead of being claimed. Unknown hybrid ports,
varying blob trees, higher-level networks and unrestricted-candidate hardness
remain outside the package.
