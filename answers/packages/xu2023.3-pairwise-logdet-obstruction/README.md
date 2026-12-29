# When pairwise distances determine the tree of blobs

[Research paper](docs/paper.pdf) · [LaTeX](docs/paper.tex) · [Proof map](docs/theorem-map.tsv) · [Scope](COVERAGE.md) · [Verification](docs/AUDIT.md)

**Catalogue question `xu2023.3`. Claimed. AI reviewed and Lean verified.**

The unrestricted identifiability conjecture fails for distance sets and for population logDet in the nonclock displayed-tree model. The target is the exact bridge split system, which determines the reduced unrooted tree of blobs.

## Distance sets

Strictly positive binary level-2 networks on `A,B,C,D` have different trees of blobs, a star and `AC | BD`. Their distributions of path length agree separately for every pair, even with probabilities included. For example, both give length 8 with probability 4/5 and length 12 with probability 1/5 at `BD`. The joint laws differ. The [weighted graphs](lean/PairwiseBlob/ExampleDefs.lean) and [split and equality certificates](lean/PairwiseBlob/Decisions.lean) give the counterexample.

On binary networks, exact recovery holds under either of the following hypotheses.

* **Generic internal lengths.** For a split to exist, the sets of independently chosen sums `S_ac + S_bd` and `S_ad + S_bc` must agree whenever `a,b` lie on one side and `c,d` on the other. Disjoint paths witness failure at a false split under the stated separation condition. The condition holds on an open dense set with pendant lengths fixed. For bidirectional support error at most ε, compare sums at tolerance 4ε when the separation exceeds 8ε.
* **Clock lengths.** On one side all within-side distances must lie strictly below all cross distances. This also suffices. Internal bridges must be positive. With error at most ε require every such bridge to exceed 2ε and test for an observed gap greater than 2ε. Arbitrary coincidences of clock heights are permitted.

[Split recovery code](checks/distances.py) implements the ranking and validation tests. Pass a list of distinct labels and a dictionary of nonempty distances keyed by unordered pairs, for example `frozenset(("A", "B"))`. The return value is a set of unordered bipartitions, including pendant splits. The error bound is optional and defaults to zero. Use exact arithmetic for boundary cases.

Under the broader definition allowing a branching hybrid, moving a positive stem length to both incoming edges preserves every weighted displayed tree. The bridge disappears. This example works throughout positive length spaces and is compatible with a clock.

## Sequence distances

A positive binary level-1 triangle and a four-cycle have identical population pairwise Jukes–Cantor matrices, including the associated logDet distances, on a nonempty open region of triangle parameters. Their full site laws differ. The [fixed-pendant test](lean/PairwiseBlob/Criterion.lean) and [placement test](lean/PairwiseBlob/Order.lean) characterize the entire overlap for these shapes. The fourth-character gap is `2abcd(fg-k)` for every interior match.

This substitution example uses independent switching and fixed edge lengths without coalescence. It does not address the nonclock multispecies coalescent. See [the source comparison](RESEARCH.md) for the scope of the conjecture and related positive results.

## Reproduction

From this directory, with the pinned Lean toolchain, Mathlib dependencies and [Python requirements](checks/requirements.txt) available, run

```sh
(cd lean && lake build)
python3 -B checks/comparator.py
python3 -B checks/check_package.py
python3 -B checks/verify.py
python3 -B checks/build_archive.py --check
sha256sum -c MANIFEST.sha256
```

The [Challenge](lean/palomar/PairwiseBlob/Challenge.lean) imports definitions. The [Solution](lean/palomar/PairwiseBlob/Solution.lean) supplies the same theorem statements from the proof library. The [Comparator configuration](lean/palomar/PairwiseBlob/comparator.json) and [metadata](lean/palomar/PairwiseBlob/formalization.yaml) are under `lean/palomar/PairwiseBlob`. The [archive](palomar-source.zip) contains the manuscript, Lean project and check scripts.
