# Rooted triplet distance through incompatible clades

For two rooted trees on the same n leaves, let K be the number of pairs of overlapping, nonnested clades across the two trees. The algorithm computes the exact rooted triplet distance and the complete five-category profile in O(n+K) deterministic time and space. Nonnegative integer taxon weights give each distinct triple the product of its three weights. The paper gives an arithmetic-operation bound for rational weights.

**Partial for jansson2023.5.** The bound is linear when K=O(n); K can be quadratic. The same rooted-tree question occurs in jansson2017.4 and in the triplet portion of sand2013.1. The general unrooted quartet runtime remains open.

## Earlier results

Jansson, Mampentzidis and Sandhya ask for linear time in their 2023 paper, §6 p. 18, and their WABI 2019 version, §6 p. 1:13. Brodal et al. give O(n log n) for general input. Jansson and Lee obtain O(n√log n) for two caterpillars. Weller enumerates all differing triples of two binary trees in O(n+d). Bansal, Dong and Fernández-Baca, §7, count five categories through dense clade intersections. The repository's PR #156 achieves O(n+q₁q₂) for internal-vertex counts and includes product weights. Lafond's WABI 2026 Lemma 5 and Theorem 6 construct the unweighted incompatibility graph in O(n+K). This draft adds the two intersection moments, a chain summation and the sparse five-category evaluation. The precise source links and hypotheses appear in [the paper](docs/paper.pdf).

## Running the algorithm

Use `Tree(children, n)` from `checks/triplets.py`. In each child array the first n entries are empty, identifying taxa 0 through n−1. Internal vertices have at least two children and follow their children in postorder. Each tree has a single root at the last position and the two trees share their taxon identifiers. `profile(first, second, weights)` accepts nonnegative integer weights, with units as default. It returns the five counts (same resolved, differently resolved, first-only resolved, second-only resolved, both fans) and K. The question's distance is the sum of entries 2 through 4 using one-based numbering.

```python
from triplets import Tree, profile
a = Tree([[], [], [], [0, 1], [3, 2]], 3)
b = Tree([[], [], [], [1, 2], [0, 3]], 3)
assert profile(a, b) == ((0, 1, 0, 0, 0), 1)
```

Run `python checks/verify.py` for the independent finite checks. The included `checks/results.json` records 56,390 exhaustive small hierarchy-pair tests, 450 larger weighted cases, 5,912 inversion-reduction cases and 41 cubic-distance examples with a single crossing pair. The small tests include every ordered pair of rooted hierarchies through five distinct taxa. The independent oracle uses explicit descendant sets and loops over three-element subsets. The first two suites compare every crossing and both of its moments against direct intersections.

## Formal package and verification

[TeX](docs/paper.tex), [PDF](docs/paper.pdf), [definitions](lean/CladeTriplets/Defs.lean) and [theorem statements](lean/CladeTriplets/Results.lean) are included. Eight library proofs and the eight matching challenge proofs are unfinished. The eight solution declarations use the corresponding library theorems. The formal visit bound concerns the explicit path unions. The detailed implementation complexity, the concrete extremal examples, and the tree representation of the inversion formula are in the paper. Lean compilation and kernel replay are deferred.

The PDF built with latexmk. The finite program, static source check, shared-definition synchronization, Palomar v0.4 schema, comparator target alignment and source-tree package correspondence were checked. External registry submission is pending.
