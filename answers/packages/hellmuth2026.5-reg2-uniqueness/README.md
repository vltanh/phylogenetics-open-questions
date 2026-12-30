# When sparse LCA comparisons determine the 2-regularization

The [paper](docs/paper.pdf) gives a polynomial-time characterization for [hellmuth2026.5](../../../questions/hellmuth2026.5.json). It considers all finite directed acyclic graphs on the given leaves with exactly the observed comparisons. A pairwise least common ancestor (LCA) may be undefined. The sparse relation compares defined pairs sharing one leaf.

Construct the least closed cluster table on the observed pairs. The regularization is unique exactly when no absent pair can be added and no forced row can gain a new leaf followed by closure without changing the sparse relation. The same tests decide uniqueness of the full non-strict LCA relation.

Optional pair supports can be chosen independently. If there are $k$ optional pairs, there are $2^k$ supports and at least that many distinct regularizations. The possible leaves in a single row can depend on one another. [Examples](RESEARCH.md) illustrate the distinction.

## Running the test

Use Python 3.11 or later and the standard library.

```sh
python3 -B code/identify.py examples/unique-undefined.json
python3 -B code/identify.py examples/ambiguous-membership.json
python3 -B code/identify.py --choices examples/nonjoint-membership.json
python3 -B checks/verify.py
```

The input is JSON. `leaves` lists distinct nonempty strings. Each entry of `comparisons` is an ordered pair of doubletons with exactly one common label. The first LCA is below or equal to the second. All unlisted comparisons are absent.

* A unique result supplies a Hasse DAG and a realizing DAG.
* An ambiguous result includes an alternative regularization and a DAG that realizes it. The output identifies a feasible new pair or leaf.
* An inconsistent result gives forced comparisons missing from the input.

With `--choices`, consistent results include the forced pairs with required and individually possible leaf sets, the optional and impossible pairs, and the exponent `support_exponent` of the support count. The [implementation](code/regularization.py) uses bitsets and cached Horn closures.

## Verification

The [proof guide](docs/FORMALIZATION.md) covers reachability orders, DAG witnesses, leaf-fixing isomorphisms, support choices and uniqueness. The paper explains the graph operations and time bounds. The [source review](docs/REPORT.md) discusses the literature and test scope. See [local verification](SUBMISSION.md) for the pinned Lean build, Comparator, declaration audit and archive checks.
