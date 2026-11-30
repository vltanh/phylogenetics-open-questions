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

Searches through 29 November 2026 (America/Chicago) covered the original title and DOI, NNI with `3k+3`, `3k`, `2k+5`, path independence coefficients, and cumulative `A_k` alignments. The search did not locate an earlier sharp exact-score NNI threshold or the complete coefficient formulas proved here. Additional searches for cumulative/all-at-most-k parsimony, rearrangement, nonincreasing score-layer weights, and Boltzmann character models found no primary source stating the global cutoff bound and exact equality/weight criteria in the form proved here. The underlying score-count symmetry is established literature, and the added global argument is explicitly credited as a consequence of it. These searches are bounded checks, not assurances of priority.

The later article **A Complete Characterization of Pairs of Binary Phylogenetic Trees with Identical A_k-Alignments**, [DOI 10.1007/s00026-026-00848-4](https://doi.org/10.1007/s00026-026-00848-4), addresses equality and identifiability of alignments. That issue is distinct from minimizing their parsimony score. It is not used as a proof dependency here.

### Prior-art correction: cumulative injectivity and cherry reconstruction

Following reference 20 of Wilde–Fischer on 29 November 2026 located Chengyang Qian, Yaokun Wu, and Min Xie, **Phylogenetic tree reconstruction from split systems of bounded parsimony scores**, [primary author PDF](https://math.sjtu.edu.cn/faculty/ykwu/data/Paper/split202507.pdf), linked from [Yaokun Wu's publication page](https://math.sjtu.edu.cn/faculty/ykwu/Papers.php). This source was missed by the earlier keyword screen. It already proves:

- cumulative injectivity at `n >= 2k+5` (Theorem 1.2), including nonbinary phylogenetic trees;
- reconstruction from the common labelled cherry-minor family at `n >= 9` (Theorem 1.3);
- cherry recognition at `n >= 2k+3` by paired VC dimension (Theorem 3.12);
- sharpness of the cumulative injectivity cutoff (Theorem 6.2).

The independently rediscovered structural route in `RESEARCH_CHECKPOINT.md` is therefore retired as prior work. Neither cumulative injectivity nor the cherry-minor theorem is claimed as new. The global equality criterion in the current paper, combined with Qian–Wu–Xie's injectivity, yields sharp global cumulative maximum-parsimony uniqueness among binary competitors as a cited mathematical consequence. Their structural theorem is not inserted into Lean as an axiom or an interface assumption, and that corollary is outside the standalone target list.

The new `Correlation.lean` module retains a different concrete quantitative derivation for binary trees: the signed endpoint generating function, a coefficientwise separator comparison, and a pairwise match-count criterion with a sharp noncherry tie family. Qian–Wu–Xie's Section 7 explicitly asks for efficient implementation of the cherry-recognition step for explicitly listed split systems. The supplied algorithm uses `O(n²L)` elementary additions and `O(n²)` counters for an alignment of `L` characters. Their stated recognition test uses paired VC dimension, rather than this counting statistic. Searches of that source for Hamming distance and generating functions, and broader primary-source searches for parsimony pair correlations and cherry counts, did not locate the formula here. The general recognition conclusion and its threshold remain credited prior results; no priority guarantee is made for the alternative formula.

The parent repository audit checked existing question directories, remote branches, and open/closed PR records before this question was selected. This question had not been found in earlier work. An earlier candidate, `didier2011.1`, was stopped after the all-branch audit found prior research notes; its checkpoint is excluded from this submission.

## Limits of the result

- The sharp cutoffs are uniform over trees and incident branch sizes; individual edges can be strict below the cutoffs.
- The exact-score theorem gives a sufficient size condition plus a sharp uniform obstruction. It does not classify the sign for every size tuple; the supplied coefficient formula and calculator determine each such case exactly.
- The cumulative NNI theorem classifies all local positive and zero gaps. The global theorem rules out every negative cumulative gap and identifies equality exactly with equal cumulative alignments.
- Global exact-score maximum-parsimony optimality remains open. Global cumulative weak optimality is proved here; sharp global uniqueness follows using Qian–Wu–Xie's prior injectivity theorem. Standalone structural Lean formalization is Partial, and the duplicated mathematical checkpoint is retired.
- Arbitrary empirical alignments are outside these claims. Unequal score-layer multiplicities are covered by the global extension when they are nonincreasing in the source score; arbitrary nonmonotone multiplicities are not covered.
- Lean source review is complete for this draft, but compilation, Comparator, NanoDa, and kernel axiom audit are pending by design.
