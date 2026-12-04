# A logarithmic approximation for complete minimum quartet inconsistency

**Claimed.** We give a deterministic polynomial-time `O(log n)` approximation for the number of errors in a complete, singly resolved quartet table, via the corresponding rooted-triplet problem. The logarithmic bound improves the catalogue's earlier linear guarantee asymptotically. Choosing the lower-cost output of the two algorithms attains a factor at most `n` at every size. The constant-factor case remains open in this work. [Paper (PDF)](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Previous linear bound, PR 559](https://github.com/vltanh/phylogenetics-open-questions/pull/559)

Jiang, Kearney and Li stated the two targets in §3, Open Problem 3, p. 199 of their 2000 open-problem list. Gramm and Niedermeier restated them in their 2003 journal article on p. 724, catalogue question `gramm2003-fixedparameter.1`. Related catalogue records are `gramm2001.1` and `gramm2003-consensus.6`. [Original open-problem list](https://doi.org/10.1006/jagm.1999.1050) · [Journal restatement](https://doi.org/10.1016/S0022-0000(03)00077-1)

For a pivot taxon, triplets containing it describe an ordered partition of the other taxa by branching position along the path to the root. The algorithm fits these comparisons for each candidate pivot and chooses a balanced decomposition with the fewest errors on the rows it resolves. It continues independently within each block. The paper proves that a bounded multiple of the comparator's errors pays for each recursion depth. Trying every outgroup then transfers the guarantee to unrooted quartets.

With `L(m) = 1 + ceil(log base (8/7) of m)` the rooted factor is `C L(m)`. The quartet factor is `1 + 4(n−3)(1+C L(n−1))/n`. A triangle-cover LP gives `C=29`. Greedy packing of edge-disjoint triangles gives `C=72` and requires no external solver. For dense inputs with a set of distinct unit-weight reports on each support, selecting one representative per support adds one to the approximation factor.

## Run the solver

The Python implementation uses the LP-free method for complete, single-report inputs. A JSON quartet row `[a,b,c,d]` denotes the split `ab|cd`. Supply each four-set exactly once, with a list of distinct integer taxa. One valid input file is `{"taxa":[1,2,3,4],"quartets":[[1,2,3,4]]}`.

```sh
python3 -B checks/spine.py input.json
```

The output contains the number of input disagreements and a tree encoded as nested binary pairs. Suppress its root to obtain the unrooted topology. For complete rooted triplets, import `solve_rooted(taxa, observed)` from [spine.py](checks/spine.py). Its table maps a sorted triple to the outgroup of the reported triplet. The optional finite-size combination with PR 559 and the dense extension are manuscript results.

## Lean and Palomar

Lean verifies 33 targets covering pivot comparisons, forced-row identities, the balanced leaf count, oversized-block inequalities, support incidences, disjoint error budgets, the recursion cutoff, and the least-cost outgroup scan. The rooted charging theorem assumes the local bounds and the decomposition of the total cost. The quartet scan theorem assumes that each rooted candidate carries the required labels and satisfies the stated loss inequality.

The paper proves the full comparison fitter guarantee, the tree-level rooted and quartet guarantees, the dense-input reduction, and polynomial running time. [Proofs](lean/QuartetLog/Results.lean) · [Support charges and outgroup selection](lean/QuartetLog/Charging.lean) · [Palomar metadata](lean/palomar/QuartetLog/formalization.yaml) · [Comparator](lean/palomar/QuartetLog/comparator.json)

```sh
cd lean
lake build
```
