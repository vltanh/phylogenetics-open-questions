# Source review and checks

## Outcome

| Catalogue row | Outcome proposed for the research ledger | Source and scope |
|---|---|---|
| hein1996.1 | Partial overall, Literature for the rooted binary question | Hein et al., pp. 154, 165 and 169. Rooted binary input is the scope of the original Fig. 14 algorithm. The authors also assert an unrooted extension on p. 154. |
| shi2016.1 | Literature | Shi et al., §5 p. 142 asks to beat 2.5 on two rooted binary trees. Olver et al., Theorem 17 achieves 2. This row has no unrooted qualification. |
| shi2016.2 | Related, separate runtime target | The same paragraph asks for subquadratic time at factor 2.5. The cited quadratic algorithm alone gives no such bound. |
| rodrigues2001.1 | Related, different prescribed technique | Rodrigues, Sagot and Wakabayashi, §5 p. 169 suggest a transaction charging bound with cuts per eliminated link. Olver et al. use a global primal-dual bound. The numerical guarantee does not implement that transaction proposal. |

Hein, Jiang, Wang and Zhang define rooted unordered trees with unique leaf labels on p. 154, specify the transfer on pp. 155 and 164, and ask to improve their ratio on p. 169. Their Lemma 7 omits the root marker and Theorem 9's analysis is incorrect. Rodrigues, Sagot and Wakabayashi (2007), Theorem 12, prove a tight factor four for that algorithm on their binary forest problem. Allen and Steel (2001), Fig. 3, give rooted and unrooted counterexamples to the unmarked SPR identity. Their Theorem 2.13 identifies unrooted forest cuts with TBR. Bordewich and Semple, Theorem 2.1, establish the rooted distance after marking the root. Olver et al. explicitly prescribe the added leaf in §2, p. 816, returning a feasible forest in Theorem 8 and bounding its cut count in Theorem 17. Appendix A gives quadratic word-RAM time. All these hypotheses match the rooted binary question. [Hein et al.](https://doi.org/10.1016/S0166-218X(96)00062-5) · [Rodrigues et al.](https://doi.org/10.1016/j.tcs.2006.12.011) · [Allen and Steel](https://doi.org/10.1007/s00026-001-8006-8) · [Bordewich and Semple](https://doi.org/10.1007/s00026-004-0229-z) · [Olver et al.](https://doi.org/10.1007/s10107-022-01790-y)

Dempsey, van Iersel, Jones and Zeh identify a sub-three approximation for TBR on two unrooted binary trees as a remaining target in the concluding discussion of their 2025 paper. We found no such guarantee for TBR or for literal unrooted SPR. The unrooted metrics diverge even with two binary input trees. The new linear test and Corollary 3 of our note compare **two rooted forest conventions**. They answer neither unrooted approximation question. [Dempsey et al.](https://doi.org/10.1016/j.ipl.2025.106572)

The Formal Phylogenetics catalogue identified the questions. We read the local journal PDFs for Hein, Allen–Steel, Bordewich–Semple, Rodrigues (2001, 2007), Shi, and Olver, and the unrooted discussion by Dempsey et al. We searched the catalogue, earlier package material and titles and descriptions of 674 open, merged and closed GitHub PRs through #674 for the two IDs, the transaction question, subtree-transfer distance and agreement-forest approximation. No matching question package turned up. The marker test and exhaustive comparison are contributions of this note. No priority claim is made for the elementary corollary. [Repository snapshot](https://github.com/vltanh/phylogenetics-open-questions/tree/f1b72f26a0a0763302ac7caf90e0f060fc6fd719) · [Shi et al.](https://doi.org/10.1007/s10878-015-9921-7) · [Rodrigues et al. (2001)](https://doi.org/10.1007/3-540-44666-4_19)

## Formalization bridge

The Lean types use binary fork expressions, taxa numbered from zero, and equality of cluster families for unordered rooted isomorphism. Each input has exactly one copy of each taxon. A vertex is represented by its descendant leaf set, which is unique in a binary phylogeny. Intersecting clusters with a block and dropping empty sets and duplicates implements restriction and unary suppression. The `InSpan` predicate requires a vertex to meet a block and lie below every common ancestor of the block. `Transfer` implements the pendant-block equivalence proved in the first paragraph of the note. The relation permits regrafting above the residual root. The fresh marker has index `n`.

| Paper result | Lean declarations | Source dependency |
|---|---|---|
| Corrected distance identity | `marked_distance` | Bordewich–Semple Theorem 2.1 |
| Theorem 1 | `approximation`, `quadratic_approximation` | Olver et al. Theorems 8 and 17 and Appendix A |
| Proposition 2 | `attach_iff`, `linear_receivers` | The span extension and two traversals in the paper |
| Corollary 3 | `marker_cost`, `zero_gap_iff` | Dropping the marker or adding a singleton, then applying Proposition 2 |

The two algorithm existence statements use a finite word-RAM program with indirect memory access. Input is a preorder encoding of each tree. With `n` original leaves, words use a constant times `floor(log2(n+2))+1` bits. Output color class indices encode the partition on the marked tree, or one receiver flag per original leaf for the linear algorithm. The existence proofs, including the translation from the published Red-Blue algorithm to this RAM, remain unfinished. The Python implementation uses the equivalent adjacency-list input described in the manuscript.

## Verification

The comparison enumerates valid partitions by actual unsigned vertex paths in each tree and checks the induced rooted clusters independently from the visibility traversal. In the following counts, tree pairs are unordered with equality allowed.

| Leaves | Tree pairs | Feasible unmarked partitions across pairs | Pairs for which the marker costs one |
|---:|---:|---:|---:|
|1|1|1|0|
|2|1|2|0|
|3|6|27|0|
|4|120|1,080|12|
|5|5,565|92,610|480|

The note was typeset twice with pdfLaTeX and the final PDF inspected with pdfinfo and pdftotext. The standalone archive was extracted and compared to the distributed sources. Seven Challenge theorem headers agree textually with the implementation and Solution. Six implementation declarations have an explicit `sorry`. Only `approximation` has a written, uncompiled proof, and it depends on the unfinished `marked_distance`. All seven Challenge proofs are intentional placeholders. Lean elaboration, axiom auditing, Comparator and Palomar preflight were deferred. No submission to the registry was made.
