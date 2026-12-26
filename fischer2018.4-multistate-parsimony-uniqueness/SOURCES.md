# Source screen and research record

Screened 29 November 2026 (America/Chicago). The repository's existing work and pull requests
were screened by the coordinating agent before assigning this question. This
directory does not extend an already-worked `steel1995.2` character-count result.

## Primary sources

| Source | Relevance to selection and proof |
| --- | --- |
| [Fischer (2019), DOI 10.1016/j.ympev.2019.03.013](https://doi.org/10.1016/j.ympev.2019.03.013); [preprint](https://arxiv.org/abs/1808.07098) | Original multistate question. Establishes binary score-two recovery at at least nine taxa and discusses extension to more than two states. |
| [Wilde and Fischer (2023), DOI 10.1016/j.dam.2023.08.005](https://doi.org/10.1016/j.dam.2023.08.005) | Later bounds for defining binary trees with parsimony alignments. Distinguishing trees is different from being their unique maximum-parsimony optimizer. |
| [Fischer (2025), DOI 10.1007/s00026-024-00725-y](https://doi.org/10.1007/s00026-024-00725-y) | Correctness of binary low-score parsimony in an NNI neighborhood; a local competitor class. |
| [Wilde and Fischer (2026), DOI 10.1007/s00026-026-00848-4](https://doi.org/10.1007/s00026-026-00848-4) | Complete characterization of pairs with identical binary `A_k` alignments; published 11 September 2026. Does not supply the multistate global score-two recovery theorem used here. |
| [Fitch (1971), DOI 10.1093/sysbio/20.4.406](https://doi.org/10.1093/sysbio/20.4.406) | Standard unordered parsimony recursion and elementary convexity interpretation. |
| Buneman (1971), *The recovery of trees from measures of dissimilarity* | Classical compatible split representation. |
| Semple and Steel (2003), *Phylogenetics*, Oxford University Press | Standard split and convex-character background. |

No earlier theorem with the full `r ≥ 3, n ≥ 5` scope and sharp quartet obstruction
was located in this screen. Priority is unconfirmed until specialist review;
the source authors have not been contacted.

## Decisions and established results

The target was chosen because the question is long-standing, the score-two
boundary case is structurally accessible, and a uniform global uniqueness
theorem settles all taxon counts for a biologically relevant four-state alphabet.

An initial split-repair count required two corrections before being retained:
deleting a taxon can merge two original split sides, and only partitions with
one singleton can be identified uniquely with a deleted taxon. Both factors are
explicit in the current proof. The valid witness condition rules out partitions
with two singleton blocks.

Established: the general three-repair lemma; the incidence bound; the exact
oriented-to-unordered accounting; all five-taxon cases; sharp quartet failure;
the unresolved-competitor extension on paper; and preservation under arbitrary
nonnegative low-score additions. The quantitative lower bound is retained,
rather than only a qualitative uniqueness statement.

## Work deliberately left open

- The full multistate `A_k` problem for `k ≥ 3`.
- A sparse character sample with a practical recovery algorithm and guarantees.
- Primitive graph formalization of the bridges listed in `VERIFICATION.md`.
- A possible stronger leaf-deletion inequality such as `W ≥ (n−4)d`, which was
  considered but is not required or asserted here.

The complete score-two alignment has at most
`choose(2n−3,2)·r(r−1)²` labelled columns, hence `O(n²r³)` columns. Indeed,
choose the two changing edges of a minimum extension and properly colour the
three resulting components. The full unfiltered character space has `r^n`
elements; it should not be confused with the fixed-score alignment. The main
result remains a theoretical reconstruction theorem, not a claim of a
practical algorithm from arbitrary data.

The [general-k checkpoint](research/GENERAL_K_CHECKPOINT.md) records a new
complete mathematical argument for eventual large-alphabet recovery with a
sharp taxon threshold, its independent checks, and the outstanding concrete
formalization and priority work. It is explicitly Partial and is outside the
main paper's formalized scope and Palomar declarations.
