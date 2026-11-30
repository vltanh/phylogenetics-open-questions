# Additive leaf-depth scores with the Sackin minimizers

Fischer asked how the minimizers of Sackin’s index relate to the optima of other tree balance indices (catalogue question fischer2021.2). For an arbitrary real score that adds a cost $f(d)$ at each tip of depth $d$, this project classifies both containment and equality of the sets of minimizers at every leaf count. [Draft paper](paper.pdf) · [LaTeX source](paper.tex) · [Original question](https://doi.org/10.1007/s00026-021-00539-2)

The cost of expanding a tip is $D(d)=2f(d+1)-f(d)$. Every Sackin minimizer also minimizes the new score exactly when $D$ is nondecreasing for $d\ge1$. The two sets of minimizers agree exactly when $D$ is strictly increasing. A comparison between two explicit trees at each power-of-two size detects every failure of these criteria.

The paper gives the exact minimum, decomposes the excess into contributions from individual tips, and bounds the number of tips outside the optimal depths using the neighboring expansion costs. Its applications cover geometric penalties and the entropy used in the $B_2$ balance index. Pairwise or clade-dependent scores require other arguments. Parker and Ram's imbalance lattice and the prior $B_2$ extremal theorem are discussed in the introduction. [Parker and Ram](https://doi.org/10.1137/S0097539796311077) · [Bienvenu, Cardona and Scornavacca](https://www.normalesup.org/~bienvenu/articles/BienvenuJOMB2021.pdf)

## Paper and Lean correspondence

All numbered statements concern arbitrary finite rooted full binary trees. In Lean, optimality quantifies over every tree of the same size. The proof uses the actual recursively computed leaf score and requires no hypotheses about the shape beyond those in the paper. [Lean source](DepthIndices.lean)

| Result | Declaration in the namespace DepthIndices |
| --- | --- |
| Weak and strict classification, including necessity | weak_classification, classification |
| Sackin minimizers and attainment of the minimum | sackin_minimizers, balanced_leaves, balanced_profile, band_score, optimum_expanded |
| Exact excess and its strict equality cases | score_decomposition, nonnegative_gap, gap_zero_iff |
| Comparisons on pairs of power-of-two trees | test_gap, weak_tests_iff, strict_tests_iff |
| Excess per exceptional tip and total stability bound | per_leaf_stability, stability |
| Exponential penalties and Shannon entropy | geometric_step, geometric_minimizers, neg_geometric_minimizers, shannon_minimizers |

The theorem renyi_maximizers treats every positive finite Rényi order other than one using the actual logarithmic entropy of the fair-split masses. The Shannon result supplies order one. [Entropy proofs](Entropy.lean)

## Reproduction

Run these commands in this directory using the pinned Lean toolchain.

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 verify.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~

The independent checker enumerates 19,766 unordered binary shapes on two through sixteen leaves. It compares five families of additive scores, checks the two extremal cumulative dyadic mass profiles, and tests the Sackin excess bound. [Exact enumeration](verify.py)
