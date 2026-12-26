# A sharp parsimony threshold for tree bisection and reconnection

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean statements](lean/palomar/ShortTBR/Solution.lean)

For common binary flip probability 0 < p < 1/2, every finite binary tree strictly beats every TBR neighbour in expected parsimony exactly for p ≤ p∗, where 0.116412549225 < p∗ < 0.116412549226. The infimum of the gaps is positive below p∗ and zero at p∗. Above p∗ a finite NNI can improve the score.

A tree bisection and reconnection (TBR) can move either or both ends of a cut edge arbitrarily far. The paired Fitch recursions compute the score difference on a common sample. At equal rates, keeping the correlation with the original endpoint gives the same threshold as for a [nearest-neighbour interchange](../steel2007-challenges.3-nni-parsimony/README.md).

For independent binary sites with edge probabilities in [u,P], 0 < u and 96P² ≤ u, each TBR rival has mean excess at least u/2. The probability of any TBR tie or loss on m sites is at most (2n)³ exp(−mu/8).

[Steel and Penny](../../../questions/steel2006.1.json) ask about the global parsimony optimum. [Steel’s PC2](../../../questions/steel2007-challenges.3.json) asks about the sample length for global recovery. The [equal-length case of PC2](../../../questions/steel2007-challenges.4.json) includes lengths near 0.1. For 0 < t ≤ 0.1 the binary flip probability satisfies p ≤ t < p∗, so the TBR gap is uniform in the tree at each such length. Global recovery remains open.

## Formal scope

Lean proves the short-edge gap and tail in the cut model, the equal-rate moment identity and the improving witness outside Region. The sharp positive direction and uniform subcritical estimates use Tests, the finite inequalities checked by the external polynomial calculation. The graph results assume Neighborhood. The paper supplies the graph representation and the zero infimum at the boundary. The unconditional graph propositions in GraphGoals are outside the verified targets.

[Definitions](lean/ShortTBR/Model.lean) · [Independent challenge](lean/palomar/ShortTBR/Challenge.lean) · [Comparator](lean/palomar/ShortTBR/comparator.json)

| Declaration in `ShortTBRChallenge` | Manuscript |
|---|---|
| `pointwise_change` | Equation (2), change of disjointness indicators |
| `short_edges` | Theorem 2, per-cut gap and sample bound |
| `equal_graph` | Theorem 2, equal probabilities under Neighborhood |
| `unequal_graph` | Theorem 2, variable probabilities under Neighborhood |
| `path_identity` | Lemma 3, expected score difference |
| `word_min` | Lemma 4, reduction to words of triangle vertices |
| `strict_gap` | Theorem 1, cut preference given Tests |
| `strict_graph` | Theorem 1, graph preference given Tests and Neighborhood |
| `witness_gap` | Theorem 1, complete-fringe gap |
| `transition` | Theorem 1, threshold bracket and transition given the polynomial tests |
| `site_tail` | Theorem 1, concentration from a positive gap |
| `graph_tail` | Theorem 1, union bound given a uniform gap and Neighborhood |
| `uniform_gap` | Theorem 1, subcritical uniformity given Tests and simultaneous bound under Neighborhood |
| `counterexample` | Theorem 1, finite improving witness outside the criterion |

## Reproduction

Use Python 3.10 or later with assertions enabled. Run from the package directory.

```sh
python3 -B checks/certificate.py
python3 -B checks/paths.py
python3 -B checks/enumerate.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

[Certificate](checks/certificate.py) checks signs of integer coefficients for y ≥ 5/9. [Path checks](checks/paths.py) construct every cut and reattachment on labelled binary trees through six leaves, compare the resulting neighbourhood with the split definition, and check each pattern and the exact mean at p = 1/10. [Enumeration](checks/enumerate.py) minimizes over all assignments and checks the pointwise, mean and exponential moment estimates at p = 1/96 and p = 1/400000.
