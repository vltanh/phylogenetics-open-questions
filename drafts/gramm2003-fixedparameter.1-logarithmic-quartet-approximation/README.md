# A logarithmic approximation for complete minimum quartet inconsistency

**Claimed.** We give a deterministic polynomial-time `O(log n)` approximation for the number of errors in a complete, singly resolved quartet table, via the corresponding rooted-triplet problem. This improves the catalogue's earlier linear guarantee. Taking the better-scoring of the two outputs gives the requested factor at most `n` on every input. **The constant-factor question remains open.** [Paper (PDF)](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Previous linear bound, PR 559](https://github.com/vltanh/phylogenetics-open-questions/pull/559)

Jiang, Kearney and Li stated the two targets in §3, Open Problem 3, p. 199 of their 2000 open-problem list. Gramm and Niedermeier restated them in their 2003 journal article on p. 724, catalogue question `gramm2003-fixedparameter.1`. Related catalogue records are `gramm2001.1` and `gramm2003-consensus.6`. [Original open-problem list](https://doi.org/10.1006/jagm.1999.1050) · [Journal restatement](https://doi.org/10.1016/S0022-0000(03)00077-1)

For a pivot taxon, triplets containing it describe an ordered partition of the other taxa by branching position along the path to the root. The algorithm fits these comparisons for each candidate pivot and chooses a balanced decomposition with the fewest errors on the rows it resolves. It continues independently within each block. The paper proves that a bounded multiple of the comparator's errors pays for each recursion depth. Trying every outgroup then transfers the guarantee to unrooted quartets.

With `L(m) = 1 + ceil(log base (8/7) of m)` the rooted factor is `C L(m)`. The quartet factor is `1 + 4(n−3)(1+C L(n−1))/n`. A triangle-cover LP gives `C=29`. Greedy packing of edge-disjoint triangles gives `C=72` and requires no external solver. For dense inputs with a set of distinct unit-weight reports on each support, selecting one representative per support adds one to the approximation factor.

## Run the solver

The Python implementation uses the LP-free method for complete, single-report inputs. A JSON quartet row `[a,b,c,d]` denotes the split `ab|cd`. Supply each four-set exactly once, with a list of distinct integer taxa. One valid input file is `{"taxa":[1,2,3,4],"quartets":[[1,2,3,4]]}`.

```sh
python3 -B checks/spine.py input.json
```

The output contains the number of input disagreements and a tree encoded as nested binary pairs. Suppress its root to obtain the unrooted topology. For complete rooted triplets, import `solve_rooted(taxa, observed)` from [spine.py](checks/spine.py). Its table maps a sorted triple to the outgroup of the reported triplet. The optional finite-size combination with PR 559 and the dense extension are manuscript results.

## Exact checks

```sh
python3 -B checks/verify.py
python3 -B checks/verify.py --all-five-rooted
```

The checker independently enumerates binary trees and evaluates their induced topologies from clades. All 729 comparison tables on four labels satisfied the weak-order bound. All 81 rooted four-label tables and all 243 unrooted five-label tables gave optimal trees.

| Additional input family | Tables | Optimal outputs | Largest observed cost/optimum |
|---|---:|---:|---:|
| All rooted, 5 labels | 59,049 | 49,046 | 5/2 |
| Mixed sample, rooted, 5 labels | 397 | 369 | 5/2 |
| Mixed sample, unrooted, 6 labels | 360 | 340 | 7/5 |
| Mixed sample, rooted, 6 labels | 1,918 | 1,883 | 3/2 |

The sixteen-label tests achieved the certified optima of zero and one on planted rooted and unrooted data. The changed inputs contain independently inconsistent restrictions, which certify the one-error lower bounds.

## Lean and Palomar

**Uncompiled draft.** The definitions model labelled binary trees, complete table validity, rooted and quartet costs, pivot fitting, both cover choices, recursive spine selection, and outgroup scoring. The code represents an optimal rational cover by a minimizer. The manuscript supplies its polynomial-time implementation via linear programming. [Definitions](lean/QuartetLog/Defs.lean)

There are 27 comparator targets. Twenty-four supporting statements have draft proof bodies. These cover ternary triangle consistency, forced-row comparison on a spine, balanced paths in actual binary shapes, pivot averaging, the oversized-block bounds, per-level charging, path decay and the anchor inequality. The three full guarantees, `ordered_fit`, `rooted_algorithm` and `quartet_algorithm`, each contain one explicit `sorry`. No definitions contain holes. The Challenge template contains its 27 conventional target placeholders. The strict axiom audit will reject the three pending proofs until they are completed. No Lean build or kernel replay was performed. [Results](lean/QuartetLog/Results.lean) · [Palomar metadata](lean/palomar/QuartetLog/formalization.yaml) · [Comparator](lean/palomar/QuartetLog/comparator.json)

The v0.4 metadata, registry source requirements and synchronization of the shared Challenge definitions passed static checks. The package has the reference layout, with the Lake project under `lean/` and Challenge and Solution under `lean/palomar/QuartetLog/`. The paper PDF was built from the included TeX. The mathematical result and its publication status are distinct from the unfinished formal proof.
