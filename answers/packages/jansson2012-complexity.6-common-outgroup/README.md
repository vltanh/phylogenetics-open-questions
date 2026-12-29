# Minimum-triplet supertrees, sharp BUILD guarantees and approximation hardness

[Paper](docs/paper.pdf) · [Source](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

**Claimed for `jansson2012-complexity.6`.** For compatible rooted triplets on a fixed leaf set, the exact worst-case approximation factors of BUILD depend on which triplets are charged. Here `n` is the number of leaves, with `n ≥ 3`.

| Objective | Sharp factor |
| --- | --- |
| Additional displays | `max(1, (n−3)/2)` |
| All displays | `1 + floor(n/2) floor((n−1)/2) max(0,n−5) / ((n−1)(n−2))` |

The same common-outgroup instance attains both bounds for every `n ≥ 5`. Its triplets are also the exact intersection of a pair of input trees. BUILD is optimal through five leaves. A zero optimum forces zero additional cost in the BUILD output.

For general polynomial-time algorithms the reduction from [Minimum Label Cut](https://doi.org/10.1007/s10878-009-9222-0) rules out even a factor $2^{(\log n)^{1-\varepsilon}}$ for any fixed $0<\varepsilon<1$, unless P equals NP. The hardness holds for both objectives with linearly many required triplets and for local consensus with a variable number of input trees. The paper gives the stronger parameterized bound and discusses the gap to the best possible general approximation. See the [source discussion](docs/sources.md).

## Solve an instance

The [solver](solver.py) uses Python 3.12 or later and the standard library. Input is a JSON object with a nonempty `triplets` list. Each entry `[x,y,z]` contains distinct nonempty strings and requires the pair `x,y` against `z`. Repeated pairs in either order with the same outgroup contribute once. The optional `outgroup` field must match every entry.

```sh
python3 -B solver.py examples/two-stars.json
python3 -B solver.py --build examples/mixed.json
```

The default accepts a common outgroup and returns exact costs, the optimal Newick tree and the BUILD comparison. It uses the graph components, taking expected linear time with unit-cost labels and hash tables. On [two stars](examples/two-stars.json), the optimum has 28 total and 22 additional triplets. BUILD has 60 total and 54 additional triplets.

The `--build` option accepts general triplet sets. It rejects incompatible constraints. Otherwise it returns a Newick tree, both costs and rigorous lower bounds obtained by rounding the factor inequalities and taking their stronger implication. On the [mixed input](examples/mixed.json), BUILD displays 27 triplets with 22 additional, and at least 17 total and 12 additional are necessary. Omitting the filename reads standard input.

## Formalization

The [Lean model](lean/CommonOutgroup/Instances.lean) uses actual finite clusters, paths in the restricted pair graph, oriented displays and finite cuts. The [component construction](lean/CommonOutgroup/Calls.lean), [additional bound](lean/CommonOutgroup/Ratio.lean), [total bound](lean/CommonOutgroup/Total.lean), [simultaneous equality](lean/CommonOutgroup/Sharp.lean) and [factor transfer](lean/CommonOutgroup/Reduction.lean) are proved in Lean. The [consensus construction](lean/CommonOutgroup/ConsensusCut.lean) uses a polynomial family realizing the intersection of all feasible displays. The external complexity theorem, asymptotics and implementation are discussed in the paper.

The [Challenge](lean/palomar/CommonOutgroup/Challenge.lean), [Solution](lean/palomar/CommonOutgroup/Solution.lean), [Comparator configuration](lean/palomar/CommonOutgroup/comparator.json) and [metadata](lean/palomar/CommonOutgroup/formalization.yaml) accompany the [archive](palomar-source.zip). Subdirectories under `variants/` are independent packages and are excluded from this archive.

See the [credits](docs/CREDITS.md) and [license](LICENSE).
