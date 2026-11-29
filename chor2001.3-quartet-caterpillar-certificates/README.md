# Caterpillar certificates for quartet consistency above average

[Draft paper](paper.pdf) · [LaTeX source](paper.tex) · [Chor's original question, §26, problem 3](https://doi.org/10.4230/DagSemRep.316) · [Unrestricted algorithm](../chor2001.3-quartet-above-average/README.md)

Catalogue question chor2001.3 asks whether an unrooted tree satisfying at least $m/3+k$ of $m$ quartet votes can be found in FPT time in $k$. The companion study *Quartet consistency above the random-tree baseline* answers yes, with a deterministic $2^{O(k)}$ algorithm up to polynomial input factors. This paper determines which agreements are visible when candidate witnesses are restricted to caterpillar trees.

Each quartet has an exact representation by eight positive ternary betweenness votes. The excess of every order doubles. After centering independently on each four-set, the rational space of quartet objectives invisible to all caterpillars has dimension $2\binom n4-2\binom n3+\binom n2$ for $n\ge4$.

The first obstruction occurs on six taxa. Five perfect matchings partition the edges of $K_6$ and produce a single unit vote per four-set. Every caterpillar satisfies five of the fifteen votes; ten other trees satisfy six. For every sufficiently large $n\equiv6 \pmod{360}$, complete lists exist for which every caterpillar scores exactly $m/3$ and an unrestricted tree scores at least $m/3+m/105$. The construction uses a Steiner design and tree restriction counts.

## Reproduce

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 verify.py
~~~

[The order solver](caterpillar.py) accepts rows `(a,b,c,d,w)` for quartet `ab|cd`, with distinct integer taxon IDs and nonnegative integer weights. `project(rows)` calculates the triple loads, `constant_scores(loads)` checks whether all orders tie, and `best_order(taxa,rows)` returns an optimal caterpillar order and its score. The exact subset solver uses $O(2^n(n+s))$ arithmetic operations for $s$ stored triples. The FPT result in $k$ for this restriction uses the published betweenness algorithms cited in the manuscript.

[The independent checker](verify.py) compares 62,280 weighted order evaluations with the projection and exact subset solver, scores all 105 six-leaf trees directly from path distances, and checks the rational rank formula for $4\le n\le9$. Two passes of pdflatex rebuild the paper.

## Formal correspondence

The namespace is `CaterpillarProjection`. The manuscript's table of claims records the assumptions and remaining mathematical steps.

| Manuscript claim | Lean coverage | Argument in the paper |
|---|---|---|
| Weighted projection | [OrderCertificates.lean](OrderCertificates.lean) proves `projection_score` and `certificate_iff` for every finite signed integer vote list, injective rank function and integer $k$, using the eight-vote expansion. [CaterpillarFilter.lean](CaterpillarFilter.lean) proves the interval identity and the six-rank block reversal calculation for all ternary configurations. | Aggregation to minimal nonnegative middle weights and inference of the global constant-score equivalence from local reversal. |
| Exact projection kernel | [LocalEdges.lean](LocalEdges.lean) proves `annihilator_iff` and injectivity of the potential representation on distinct-label coordinates. [NullDimension.lean](NullDimension.lean) constructs a linear equivalence and proves `annihilator_dimension` for every finite linearly ordered set of at least four labels. | Coordinate identification of the equations with the adjoint of the specified projection and the two rank-nullity subtractions. |
| Smallest complete obstruction | [SixCertificate.lean](SixCertificate.lean) proves `six_complete_gap`, including vote completeness, the exact score for every permutation and optimum for the six-leaf tree encoding. `six_cherry_scores` verifies the complete perfect-matching score distribution. | Classification of the two unlabeled binary tree shapes and their coding. |
| Complete asymptotic family | [DesignWitness.lean](DesignWitness.lean) proves `design_witness` for every finite block set and nonempty finite host set with at least one seventh central restrictions in each column. It selects actual complete ballots, proves the caterpillar score for every choice of local orders, and supplies a single host attaining the stated gain. | The uniform six-leaf restriction count, assembly through design incidence and Keevash's existence theorem. |
| Original FPT decision of question chor2001.3 | The companion package [chor2001.3-quartet-above-average](../chor2001.3-quartet-above-average/README.md) has its own proof modules and verifier. | Its unrestricted algorithm and complexity theorem are attributed to that draft. |
