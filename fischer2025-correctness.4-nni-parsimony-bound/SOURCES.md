# Sources and research scope

## Original question

Catalogue ID: `fischer2025-correctness.4`.

Mareike Fischer, **On the correctness of Maximum Parsimony for data with few substitutions in the NNI neighborhood of phylogenetic trees**, *Annals of Combinatorics* 29 (2025), 615–635.

- DOI: https://doi.org/10.1007/s00026-024-00725-y
- Primary author manuscript: https://arxiv.org/html/2403.01282v5
- Section 4 asks whether aggregate comparison improves the NNI sufficient bound; its stronger Conjecture 2 concerns global recovery at `n >= 3k+3`.

The original paper's upper regime is `n > 9k-11 + sqrt(9k^2-22k+17)`, with the convenient sufficient condition `n >= 12k`. Its counterexamples lie near the maximum possible score. This draft closes that uniform local gap by proving the sharp `3k+3` threshold, with a strictly negative example at `3k+2` for every `k >= 2`. The global conjecture is not settled.

## Background proved again where needed

- Walter M. Fitch, **Toward defining the course of evolution: minimum change for a specific tree topology**, *Systematic Zoology* 20 (1971), 406–416. The paper uses the classical correctness of the Fitch algorithm to identify the recursively defined score with the minimum-over-extensions definition. The Lean model takes the recursive score as its definition and does not include a separate graph-theoretic proof of that classical theorem.
- Mareike Fischer, Michelle Galla, Lina Herbst, and Mike Steel, **The most parsimonious tree for random data**, *Molecular Phylogenetics and Evolution* 80 (2014), 165–168, [DOI 10.1016/j.ympev.2014.07.010](https://doi.org/10.1016/j.ympev.2014.07.010), Proposition 1. It states the classical shape-independence of the complete binary parsimony-score distribution and attributes the underlying score-count formula to Steel (1993). The current global cutoff/weight proof is an elementary finite-rearrangement consequence of this known symmetry. `tree_score_generating` rederives the distribution from actual Fitch outcomes.
- Mike Steel and Mike Charleston, **Five surprising properties of parsimoniously colored trees**, *Bulletin of Mathematical Biology* 57 (1995), 367–375. The singleton-root counting formula is background; `tree_profile` rederives it for every rooted binary shape through the Fitch recursion.

The NNI generating identity is derived directly from the 81 possible root-set combinations and actual character multiplicities. In particular, it does not assume a correspondence between trees and an abstract polynomial model.

Counting caution: incrementing one coordinate of every score tuple can reach the same resulting tuple from several coordinates. The coefficient convolution used here counts each tuple once. The draft relies on its explicit Fitch-state enumeration rather than on an incremented-tuple reindexing equality in the displayed argument of the source manuscript.

## Novelty and prior-work check

Searches through 29–30 November 2026 covered the original title and DOI, NNI with `3k+3`, `3k`, `2k+5`, path independence coefficients, and cumulative `A_k` alignments. No primary source found in this search established the two sharp thresholds proved here. This is a documented search outcome, not a guarantee of priority. Additional searches for cumulative/all-at-most-k parsimony, rearrangement, nonincreasing score-layer weights, and Boltzmann character models found no primary source stating the global cutoff bound and exact equality/weight criteria in the form proved here. The underlying score-count symmetry is established literature, and the added global argument is explicitly credited as a consequence of it.

The later article **A Complete Characterization of Pairs of Binary Phylogenetic Trees with Identical A_k-Alignments**, [DOI 10.1007/s00026-026-00848-4](https://doi.org/10.1007/s00026-026-00848-4), addresses equality and identifiability of alignments. That issue is distinct from minimizing their parsimony score. It is not used as a proof dependency here.

The parent repository audit checked existing question directories, remote branches, and open/closed PR records before this question was selected. This question had not been found in earlier work. An earlier candidate, `didier2011.1`, was stopped after the all-branch audit found prior research notes; its checkpoint is excluded from this submission.

## Limits of the result

- The sharp cutoffs are uniform over trees and incident branch sizes; individual edges can be strict below the cutoffs.
- The exact-score theorem gives a sufficient size condition plus a sharp uniform obstruction. It does not classify the sign for every size tuple; the supplied coefficient formula and calculator determine each such case exactly.
- The cumulative NNI theorem classifies all local positive and zero gaps. The global theorem rules out every negative cumulative gap and identifies equality exactly with equal cumulative alignments.
- Global exact-score maximum-parsimony optimality remains open. Global cumulative weak optimality is proved here; global uniqueness is equivalent to cumulative injectivity. A separate structural research checkpoint may investigate that remaining question, without enlarging the formalized paper claims.
- Arbitrary empirical alignments are outside these claims. Unequal score-layer multiplicities are covered by the global extension when they are nonincreasing in the source score; arbitrary nonmonotone multiplicities are not covered.
- Lean source review is complete for this draft, but compilation, Comparator, NanoDa, and kernel axiom audit are pending by design.
