# Sharp seed bounds and packed algorithms for B-quartet inference

[Paper](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](SUBMISSION.md) · [Archive](palomar-source.zip)

The question `allman2023.5` concerns the cost of repeated inference. [Allman, Baños, Mitchell and Rhodes](https://doi.org/10.1007/s00285-022-01838-9) gave the B-quartet rule and [TINNiK](https://doi.org/10.1186/s13015-024-00266-2) supplies the published `O(n^5)` worklist. The catalogue question is solved by the literature. The result here is **Claimed**, AI reviewed and Lean verified.

## What the initial B rows can force

For any fixed table of quartet splits on `n` taxa, including mutually incompatible splits, the largest possible closure of `s` initial B rows is
`C(min(n,s+3),4)`. Starting with every quartet on `k ≥ 3` taxa reduces the minimum number of additional seeds for full collapse to `n − k`. All the added seeds can contain a prescribed pair of the starting taxa.

These bounds count initial labels regardless of whether they are correct. In a tree with two unresolved groups of sizes `l,r ≥ 2` joined by a single edge, suppose all true B rows are given and the remaining rows have the correct splits. A single false B row destroys all `C(l,2) C(r,2)` resolutions. The paper gives the exact collapse probability for independent errors and a branch criterion for the loss of an edge in a larger tree.

## Computing closure

For `a` active taxa and `b` rows in the closure, the packed worklist uses `4 b ceil(a/w)` block probes and at most `12 (b − s)` reports. The corresponding word RAM cost is `O(a^4 + b ceil(a/w))` given active indices and random access to the table. Reading the full table gives `O(n^4 + n^5/w)` time with word width `w = Θ(log n)` and constant-time bit operations. On matching tables one common-neighbor product pass checks closedness and at most two passes simulate each ordinary round.

The [Lean library](lean/BlobAmplification/Main.lean) proves the finite set formulas, local bit test, trace and scheduler bounds, and product simulation. The paper explains the graph interpretations and machine cost models. The Python programs use sets and integer masks.

```sh
python3 -B checks/closure.py checks/example.json
python3 -B checks/packed.py checks/example.json --width 2
python3 -B checks/packed.py checks/example.json --design 3
```

Supply distinct sortable taxon labels in `taxa` and a list of quartets in `seeds`. The default table pairs the lowest two labels and the highest two labels on each quartet. For explicit resolutions provide a `splits` array of objects with a `quartet` and a `cherry` pair. Include every nonseed quartet on the active support. The `--design K` option uses the first `K` taxa as a full block, with the first pair as anchors, and constructs the additional seeds in input order. Supply a full split table when designing seeds from explicit resolutions.

## Formalization

[Challenge](lean/palomar/BlobAmplification/Challenge.lean) · [Solution](lean/palomar/BlobAmplification/Solution.lean) · [Comparator](lean/palomar/BlobAmplification/comparator.json) · [Metadata](lean/palomar/BlobAmplification/formalization.yaml)

Run the checks in [SUBMISSION.md](SUBMISSION.md) to compare statements, build the proofs, replay Comparator and reproduce the algorithm tests. The project uses the [Apache 2.0 license](LICENSE).
