# Choosing a sequence metric and a tree rule together

In a finite experiment with finitely many reversible edit types, comparing the costs of componentwise minimal operation counts on all panels gives a finite set of prices realizing every attainable tree decision. The best decoder for average loss minimizes conditional risk at each observed matrix. At any positive sample length, no fixed decoder is optimal for all binary symmetric quartet parameters. With fixed correlations on the named edges, independent identically distributed sites and a uniform topology prior, ordinary Hamming distances preserve the best topology decision for all correlations exactly through four sites. Positional binary weights attain the full-data optimum for every length.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](../../../questions/waterman1976.3.json) · [Published comparisons](../waterman1976.3-distance-tree-choice/README.md)

## Choosing a distance

Under an average loss, use the best answer for each matrix and compare the resulting scores across possible prices. For arbitrary finite sets of attainable operation counts, compare all prices on the pooled set, including comparisons across different panels. With exact distances and no restriction on the metric family, it is possible to encode each unordered pair of distinct words. This can take substantial precision.

The binary quartet example distinguishes full-data performance from perfect recovery. All topologies have positive probability at each observation. The best tree can still depend on information missing from the Hamming matrix. A power of two as each site weight retains the disagreement at each site and allows a likelihood decoder to recover the optimal decision. The input correlations are fixed across candidate topologies and the pendant parameters follow the labelled leaves.

## Reproduction

Run `python3 -B check.py` with Python 3.10 or later. The [results](results.json) give the exact probability of choosing the correct tree for the example in Section 5. The edit costs are mismatch prices in units of the gap price. Each list gives the intervals and boundary points with the same partition of word pairs by distance. Prices at least two are equivalent. Independent evaluations use explicit ancestral signs for ordered panels and a factored likelihood for unoriented profiles.

## Verification

[Decision](lean/TreeChoice/Decision.lean) · [Cost selection](lean/TreeChoice/Choice.lean) · [Metric comparison](lean/TreeChoice/Capacity.lean) · [Threshold](lean/TreeChoice/Threshold.lean) · [Path distances](lean/TreeChoice/Paths.lean)

Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`. The audit covers the library and [Solution](lean/palomar/TreeChoice/Solution.lean). The [Challenge](lean/palomar/TreeChoice/Challenge.lean) imports the definitions and contains the target placeholders.

Lean proves the decision, edit-count reduction and metric coding theorems, positional binary decoding, the quartet likelihood identities, the four-site threshold with strict loss examples at every greater length, and incompatible optima on the same panel. The count sets, path identities, finite score table and sign model are inputs. The manuscript derives them from the applications, supplies the interpretation of the profiles and describes effective price enumeration. The five-site risk table is an exact Python calculation.

Lean proves the common-path formula, anchored isometry and sequential attachment for trees represented by spanning segments and their path length identity. It evaluates unit edit costs on Figure 3(b), verifies the failure of the opposite-sum condition and checks the nonmonotone Table 2 comparison from the reported values. The segment model and edit recurrence are supplied in the text. The empirical study remains source evidence.

## Proof map

| Declaration in `TreeChoiceChallenge` | Manuscript or source |
|---|---|
| `lengths` | Proposition 5, sequential recovery |
| `reunion` | Proposition 5, sequential recovery |
| `uniqueness` | Proposition 5, sequential recovery |
| `sequential` | Proposition 5, sequential recovery |
| `sellers` | Section 6, Figure 3(b) edit distances |
| `nonadditive` | Section 6, additive and estimated distances |
| `stability` | Section 6, quartet radius inequality |
| `jc_inverse` | Section 6, Jukes–Cantor inversion |
| `table_order` | Section 6, objective and reference distances in Table 2 |
| `choose_best` | Proposition 1, optimal use of a matrix |
| `sum_rule` | Proposition 1, optimal use of a matrix |
| `optimal` | Proposition 1, optimal use of a matrix |
| `full` | Proposition 1, optimal use of a matrix |
| `loss` | Proposition 1, optimal use of a matrix |
| `emulate` | Proposition 1, optimal use of a matrix |
| `finite_frontier` | Theorem 2, minimal script counts |
| `finite_pool` | Theorem 2, minimal script counts |
| `prune` | Theorem 2, minimal script counts |
| `argmin` | Theorem 2, minimal script counts |
| `same_minimum` | Theorem 2, minimal script counts |
| `code_range` | Theorem 3, encoding unordered pairs |
| `code_metric` | Theorem 3, encoding unordered pairs |
| `decode` | Theorem 3, encoding unordered pairs |
| `maximal` | Theorem 3, encoding unordered pairs |
| `chamber` | Theorem 2, selection of prices and rules |
| `representatives` | Theorem 2, selection of prices and rules |
| `reduce` | Theorem 2, selection of prices and rules |
| `best_choice` | Theorem 2, selection of prices and rules |
| `pair_test` | Theorem 3, refinement and its necessity |
| `capacity` | Theorem 3, refinement and its necessity |
| `universal` | Theorem 3, refinement and its necessity |
| `binary_metric` | Section 4, positional disagreements |
| `positional` | Section 4, positional disagreements |
| `complement` | Section 4, positional disagreements |
| `conditional` | Section 4, binary site probability |
| `trade` | Theorem 4, profiles of equal distance |
| `short_fiber` | Theorem 4, profiles of equal distance |
| `even_score` | Theorem 4, profiles of equal distance |
| `odd_score` | Theorem 4, profiles of equal distance |
| `advantage` | Theorem 4, additional sites and continuity |
| `second` | Theorem 4, additional sites and continuity |
| `smooth` | Theorem 4, additional sites and continuity |
| `parity` | Theorem 4, parity identity |
| `four` | Theorem 4, short and long alignments |
| `extra` | Theorem 4, short and long alignments |
| `crossing` | Theorem 4, short and long alignments |
| `shift` | Theorem 4, short and long alignments |
| `longer` | Theorem 4, short and long alignments |
| `threshold` | Theorem 4, short and long alignments |
| `specific` | Section 5, likelihood comparison at length five |
| `single` | Section 4, model dependence and sign invariance |
| `flip` | Section 4, model dependence and sign invariance |
