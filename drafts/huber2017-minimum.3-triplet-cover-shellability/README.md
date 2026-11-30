# huber2017-minimum.3 · When can a sparse triplet cover have no first shelling step?

Huber, Moulton and Steel asked whether every triplet cover of an unrooted binary phylogenetic tree is shellable. A twelve-leaf counterexample was published by Grünewald, Huber, Moulton and Steel. Their graph permits three insertions before reaching an incomplete closure. [Original question, Section 7(ii)](https://doi.org/10.1007/s00285-017-1117-6) · [Published counterexample, Figure 5](https://doi.org/10.1016/j.aam.2018.04.002)

This note proves a sharper threshold for **complete stalling**. For every integer n ≥ 4, some sparse triplet cover on n leaves admits no first shelling step if and only if n ≥ 14. Every order from 14 onward has an explicit caterpillar example with exactly 3(n − 2) measured cords, all essential. Consequently the fraction of all distances left unresolved by the shelling rule tends to one. Triplet cover distances still identify the weighted tree by the published reconstruction theorem. [Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex)

A sparse cover has exactly one supporting triangle per interior vertex. A first step exists precisely when two measured triangles share an edge. The four-leaf median identity certifies the quartet orientation. Counting incidences rules out complete stalling at orders 4–12. At order 13 the degree counts would force seven degree-three points, for which a second incidence count gives incompatible bounds. A certified 14-leaf cover and a one-leaf extension with three rotating attachment labels prove existence at every higher order.

## Formal results

- [Generic shell steps](TripletShelling.lean) define the rule on a measured graph and proves that the one-common-neighbor property precludes even the first insertion, for any quartet predicate.
- [Cover graphs and the first-step criterion](SharpThreshold.lean) prove `stalled_iff` for every simple symmetric graph whose triangle medians are distinct and satisfy the four-leaf identity. The module builds the incidence geometry from the actual graph triangles.
- [Binary-tree medians](TreeMedians.lean) give recursive fork addresses, prove the four-leaf identity on every proper binary tree and combine it with the sharp lower bound in `tree_stalled_lower`. That theorem assumes a finite label type of cardinality n ≥ 4, an irreflexive symmetric measured graph, n − 2 triangles, distinct medians and no possible first step. It proves 14 ≤ n.
- [Incidence bounds](ObstructionBound.lean) prove the n ≤ 13 impossibility for any three-point block system satisfying the two intersection conditions, without enumerating graphs.
- [Explicit caterpillar family](FrozenCaterpillar.lean) supplies the kernel-checked seed, the one-leaf extension and `all_sizes`. For each n ≥ 14, the theorem constructs a proper n-leaf caterpillar, proves literal coverage at every interior fork and unique middle-index support, counts its cords, exhibits a missing cord and excludes all first steps irrespective of quartet orientation. [Caterpillar median addresses](CaterpillarMedians.lean) identify each sorted triple's actual fork with its middle label. [Essential cords](EssentialCords.lean) prove that deleting any measured pair leaves some middle index with no supporting triangle.
- [Axiom audit](Audit.lean) covers the principal results. The fraction of unresolved distances is elementary arithmetic in the manuscript. The published tree-identification theorem and its algorithm are cited there.

## Reproduce

Run from this directory with the sibling [binary tree library](../dress2012.1-triplet-cover-stability/) present. The Lake package uses Lean 4.37.0-rc1 and the pinned Mathlib revision in the manifest.

```sh
lake build
lake env lean Audit.lean
python3 verify.py
```

The [independent checker](verify.py) reconstructs the published 12-leaf graph's two closure rounds, enumerates degree profiles for orders 4–13, and verifies measured triangles and first-step candidates at every order 14–200. At five orders it intersects paths in an explicit unrooted tree to identify every triangle median and checks what happens after removing each cord.
