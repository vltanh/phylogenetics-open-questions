# Selection, source audit, and remaining questions

## Question and duplicate audit

`questions.tsv` identifies `jaffe2020.1` as a theoretical algebraic question, dated 2021: compare Atteson’s NJ sufficient condition and Jaffe et al.’s Theorem 4.9 beyond their equal-edge, high-affinity discussion. The result here treats the exact two certificate sets over every finite binary tree, arbitrary heterogeneous edge affinities, and both source regimes.

The integration provenance map identifies one canonical answer package for `jaffe2020.1`, imported from PR #191. The read-only PR archive is a provenance copy; other packages only cite this answer in selection audits. No second independently developed answer for this question was identified in the repository. This is a repository audit, not a claim of exhaustive worldwide novelty.

The source and later NJ literature were searched for the requested exact comparison. No prior result establishing this particular full containment classification and universal reverse obstruction was identified. Standard operator-norm domination and entry bounds are explicitly treated as background. The new claim is the application and exact classification of the specified NJ/SNJ neighborhoods, with a uniform binary-tree argument and same-topology witness.

## Primary sources

1. Ariel Jaffe, Noah Amsel, Yariv Aizenbud, Boaz Nadler, Joseph T. Chang, Yuval Kluger, *Spectral neighbor joining for reconstruction of latent tree models*, SIAM Journal on Mathematics of Data Science 3 (2021), 113–141. [DOI](https://doi.org/10.1137/20M1365715); [open full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC8194222/). Read Equation (2) for directional determinant bounds; Equation (3) for symmetric affinities; Equation (5) for the additive negative-log metric; Equation (8) for Atteson’s certificate; Theorem 4.9 / Equation (25) for both SNJ radius regimes; Section 6 for the comparison question.
2. Kevin Atteson, *The performance of neighbor-joining methods of phylogenetic reconstruction*, Algorithmica 25 (1999), 251–278. [DOI](https://doi.org/10.1007/PL00008277). Background recovery guarantee.
3. Radu Mihaescu, Dan Levy, Lior Pachter, *Why neighbor-joining works*, Algorithmica 54 (2009), 1–24. [DOI](https://doi.org/10.1007/s00453-007-9116-4). Prior stronger NJ guarantees, explicitly acknowledged to limit the comparison’s scope.

The source bounds both directed determinants strictly between δ and ξ. Symmetric affinity is their geometric mean, so the non-strict bounds used in the proof follow. The actual largest symmetric edge affinity η can be smaller than ξ. The formal proof deliberately has separate parameters δ, ξ, and q with η=q²; it never substitutes ξ=η for an arbitrary asymmetric model.

## What was established

- Exact spectral inradius and outer radius of the Atteson box.
- Constructive one-pair witnesses for failure of forward containment, preserving all affinities strictly between zero and one.
- Cherry norm bound for every binary tree, and a stronger row-sum bound when δ≥1/2.
- Universal strict inequality τ < (η^(-1/2)−1)‖R−I‖₂ for the published SNJ radius, in both regimes.
- A complete one-inequality test: the SNJ ball is strictly contained in the Atteson box or incomparable with it; the reverse containment cannot occur.
- A strict Atteson-interior witness outside the SNJ ball obtained by shortening only pendant edges, preserving the topology and positive edge lengths.

## Boundaries and remaining work

These statements compare sufficient-condition sets in one common matrix norm. A positive matrix is not automatically a valid estimated Markov model; the forward separating spike is asserted only to preserve affinity ranges. The reverse witness is stronger and is realized by a genuine same-topology positive-edge affinity tree. Neither witness proves an algorithm failure.

Not settled here: comparative finite-sample success probabilities, expected accuracy, sharper SNJ theorems, optimal NJ or SNJ recovery neighborhoods, stronger NJ criteria, and source-model probability/distribution constraints on every possible perturbation. The old algorithmic recovery theorems remain cited background. The pinned project builds, its 18 original target signatures pass independent Lean and NanoDa Comparator checks, and all 235 development declarations pass the transitive axiom audit. These checks certify the stated mathematical certificate comparison; the original algorithmic recovery theorems remain cited background. The unpublished answer is catalogued as Claimed. A refreshed integration audit on November 30, 2026 found no second canonical package for this question and no verified complete literature answer. Archived PR snapshots are provenance copies, not additional solutions.
