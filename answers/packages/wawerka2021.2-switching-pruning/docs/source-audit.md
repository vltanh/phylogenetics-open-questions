# Source question and mathematical scope

The end of [Wawerka et al., WABI 2021, Section 5.4](https://doi.org/10.4230/LIPIcs.WABI.2021.17) and [Wawerka et al., 2022, page 13](https://doi.org/10.1186/s13015-022-00218-8) asks for polynomial detection of removed tree vertices sufficient for a deep-coalescence lower bound on general binary networks. The [manuscript](paper.pdf) treats both statements as the same question.

## Display and cost

Both articles use a binary, uniquely labelled species network. The gene tree can repeat labels or omit taxa. Equation (1) counts path length minus one on each gene edge. In particular the path from a vertex to itself has length zero. The lower-bound property is Theorem 10 in the conference paper and Theorem 12 in the journal paper.

The journal article defines display by a subgraph that subdivides a species tree. Its discussion after Lemma 7 distinguishes unlabelled-leaf pruning from unary suppression. A subdivision can be extended by choosing its parents and filling in the remaining choices. All active arcs outside it occur above its root on a unary stem. See [the extension proof](../lean/SwitchingPruning/Subdivision.lean) and [cost comparison](../lean/SwitchingPruning/SpanResult.lean).

## The missing charge test

For a nonempty gene-edge path, the first move counts one. The source Type II test for later moves counts a fork if the sibling is a nonreticulation. In the source Figure 3, reproduced as an [arc list](../checks/network.json), this can count a vertex subsequently suppressed. Its sibling has a forced incoming arc but loses every descendant taxon. Requiring that sibling to dominate a taxon makes the test exact as a local lower bound. The source Type II rule follows on tree-child networks since every vertex has a forced path to a taxon.

The recursion keeps the first moves separate so both child images may coincide with a fork image, but two strict departures must take different arcs. The [exactness test](../lean/SwitchingPruning/Certificate.lean) checks a specified trace, with the stem above the gene-root image free. The [strict example](../checks/gap.json) illustrates conflicting skipped branches. The result answers the lower-bound question. It makes no polynomial-time claim for minimizing the true displayed-tree cost or for searching all optimal traces for a passing certificate.

## Background results

[Linear dominator computation](https://doi.org/10.1137/070693217) gives the preprocessing bound. The graph-theoretic meaning of visibility is standard in [reticulation-visible networks](https://arxiv.org/abs/1508.05424). The reference program uses the parent intersection rule on a directed acyclic graph with ancestor tables.

The auxiliary optimization counts marked vertices before unary suppression. [Alimonti and Kann, Section 3](https://doi.org/10.1016/S0304-3975(98)00158-3) give APX hardness, explicitly addressing exactly cubic graphs after Figure 4. [Dvořák, Knop and Schierreich, Theorem 7](https://doi.org/10.46298/dmtcs.11591) supplies decision hardness on a subclass of simple cubic graphs. The proofs of the finite conversions appear in [Network](../lean/SwitchingPruning/Network.lean) and [Reduction](../lean/SwitchingPruning/Reduction.lean).
