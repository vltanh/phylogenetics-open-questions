# Source, novelty and problem-selection audit

Audit date: 29 November 2026. Question: `romashchenko2023.1`.

## Exact source question

N. Romashchenko, B. Linard, E. Rivals and F. Pardi, *Computing Phylo-k-Mers*,
IEEE/ACM TCBB 20(5), 2889–2897 (2023),
[DOI](https://doi.org/10.1109/TCBB.2023.3278049).
The inspected [author preprint](https://arxiv.org/pdf/2209.09242), Section 3.3,
page 9, proposes performing chained-window reuse at every recursion level,
with one call for each reachable `(start,length)` and the minimum of its
context-specific thresholds. Its algorithm uses strict `score > epsilon`
and combines window occurrences by maximum score. Those conventions are
preserved here. The journal location recorded in `questions.tsv` is Section
III-C, p. 2894.

## Successor and source-code audit

- [EPIK/IPK (2023)](https://doi.org/10.1093/bioinformatics/btad692),
  [open full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC10701097/),
  uses divide-and-conquer phylo-k-mer generation and post-computation
  information-based filtering. It does not describe all-level chained reuse.
- [IPK](https://github.com/phylo42/IPK) main commit inspected:
  `84b65e92abe67b3bbaf04cca32af41d29f25e224`.
  [`ipk/src/pk_compute.cpp`](https://github.com/phylo42/IPK/blob/84b65e92abe67b3bbaf04cca32af41d29f25e224/ipk/src/pk_compute.cpp)
  defines ordinary recursive `DCLA::DC`; `DCCW::run` invokes it for its
  half-windows. It has no all-interval demand table or all-level reuse.
  [`CHANGELOG.txt`](https://github.com/phylo42/IPK/blob/84b65e92abe67b3bbaf04cca32af41d29f25e224/CHANGELOG.txt)
  lists chained windows in v0.3.0 and later memory/serialization changes,
  without an all-level algorithm.
- The authors' [publication list](https://www.lirmm.fr/~rivals/publication/)
  and [ATGC software inventory](https://www.atgc-montpellier.fr/archives/)
  identify the above two publications for IPK. No subsequent all-level
  algorithm was located in this audit.

Queries checked with both available search engines included exact title,
`"phylo-k-mers" "chained"`, `"chained windows" "recursive"`,
`"phylo-k-mer" "memoization"`, and later IPK algorithms. Search results were
verified against primary papers and source code; unrelated k-mer/assembly
results were not treated as solutions. This is a scoped literature audit, not
an exhaustive citation proof of novelty.

## Repository exclusion audit

The parent research session audited repository base
`0960bcc7ac47dc7e28b8be676aaefecac5665507`, fetched 311 remote heads, scanned
all-history paths and commit messages, and inspected 10,482 text blobs.
There were no RAPPAS/Skmer/Romashchenko/EPIK/NSB question-family matches in
prior research packages. All-state PR searches for the exact target IDs were
empty. Four App-SpaM citations in `multi-spam.1` were background references.
Related prior placement work, including PR #165 (`misa.7`), was excluded
rather than duplicated. The parent may append its machine-readable audit
record before publication.

## Why this candidate

Three nearby computational questions were screened in parallel with older
RAPPAS and Skmer questions. `romashchenko2023.1` has an exact algorithmic
specification and a direct reusable implementation. Its desired result is
attainable without changing the probability model or the output database.

`romashchenko2023.2` asks for updates between nearby node matrices; a uniform
small perturbation can change many near-threshold memberships, so useful
results need a margin or output-sensitive update model. No closure is claimed.
`epik.1` asks for informativeness assessment during enumeration; standard
entropy bounds alone would not solve the max-over-windows and branch-score
bookkeeping. It remains untouched by this package.

The new contribution is the explicit normalized demand graph, its exact
cache-union characterization, and a complete all-level schedule. Minima,
DAG dynamic programming, and sorted threshold product joins are classical;
none is presented as a new general technique. No literature-solved question
is being represented as a newly discovered theorem.
