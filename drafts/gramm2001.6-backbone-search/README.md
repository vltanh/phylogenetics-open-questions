# Exact pruning from independent quartet placements

**Literature and Claimed for `gramm2001.6`.** Chang, Lin and Rossmanith reduced the worst-case search bounds for minimum quartet inconsistency after Gramm and Niedermeier's original paper. This package gives a pruning rule for a different deterministic search that adds leaves in a fixed order. [Original question](https://doi.org/10.1007/3-540-48194-x_23) · [Subsequent branching results](https://doi.org/10.1007/s00224-009-9165-y).

For a fixed backbone, one can minimize all costs on quartets containing at most one outside leaf by independently choosing the best edge for each outside leaf. Every simultaneous choice is realizable. If an edge receives s outside leaves, it contributes (2s−1)!! different refinements. This gives the exact restricted minimum, the number of full trees attaining it and a monotone lower bound for every descendant. The method accepts arbitrary nonnegative quartet cost triples.

[Draft paper](docs/paper.pdf) · [LaTeX](docs/paper.tex) · [Sources and credits](docs/CREDITS.md)

## Reproduce

Run `python3 -B checks/verify.py`. With all other settings held fixed, 18 seeded seven-leaf inputs required 19,170 tested prefixes using only fixed costs and 2,316 using the new bound. Both found precisely the trees accepted by exhaustive enumeration of 945 labeled binary trees per input. Counting the tied restricted optima also agreed with exhaustive enumeration on 54 backbones. The paper gives a family with a superpolynomial difference in tested nodes. These experiments measure nodes on small synthetic examples. They leave comparative wall-clock performance and comparisons with the historical FPT programs unmeasured.

In `checks/search.py`, `search(n,data,budget,lookahead)` returns all accepted trees and a count of tested prefixes. Supply every sorted quartet as a key with a three-element cost vector in the order ab|cd, ac|bd, ad|bc. Taxon 0 is the permanent outgroup. `minimum_and_count(t,n,data)` returns the optimum on the backbone's retained observations and the number of all full trees attaining it.

## Draft Lean and Palomar

Ten benchmark statements correspond to the three paper theorems. No Lean build, kernel check or axiom audit was run for this package. Four full-result proof obligations remain, covering geometric exactness of the bound, its monotonicity on the instantiated tree search, completion counting, and the separation on concrete complete inputs. The solution includes draft proofs for safe pruning, edge counts, occupancy products and the five-label finite certificate.

| Paper | Challenge targets |
| --- | --- |
| Theorem 1, exact objective and pruning | `exact_projection`, `partial_lower`, `safe_pruning`, `monotone_bound` |
| Theorem 2, completion multiplicities | `weight_one`, `edge_count`, `weight_product`, `exact_count` |
| Theorem 3, search-tree separation | `private_patterns`, `separated` |

[Challenge](lean/palomar/BackboneSearch/Challenge.lean) · [Solution](lean/palomar/BackboneSearch/Solution.lean) · [Registry metadata](lean/palomar/BackboneSearch/formalization.yaml)
