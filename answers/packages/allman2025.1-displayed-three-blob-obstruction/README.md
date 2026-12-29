# Detecting three-blobs under displayed trees

**[allman2025.1](https://doi.org/10.1007/s11538-025-01545-8) · Claimed · AI reviewed and Lean verified**

A triangle and its contraction give identical quartet concordance factors under the displayed-tree model. Even their full distributions of rooted topologies agree for every inheritance probability. The obstruction survives arbitrary pendant sampling and finite mixtures of exterior states. This answers the CF question negatively.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Statement and proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md) · [Related results](RESEARCH.md)

## What distances reveal

Recover the tripod arms at each locus from the joint distances. A trivial center permits every pair of observed arm values. At a nontrivial center some tree edge changes arms across switchings. When the tree lengths separate arm incidences, the edge forces a missing pair.

For any fixed hybrid lengths, the support criterion works generically at arbitrary level and simultaneously for every positive switching law. Independent loci give finite-sample error bounds and consistency. Under independent parental choices the covariance criterion works generically at fixed inheritance probabilities. For a triangle the covariance of the nonhybrid arms is `−γ(1−γ)t²`, where `t` is the tree length between the parents.

The paper combines metric detection with [published reconstruction theory](https://doi.org/10.1007/s11538-025-01545-8) for binary networks in the specified C4 class. The conclusion concerns semidirected topology and lengths of internal tree edges in blobs. The interpretation of induced semidirected triples and this application lie outside the Lean results.

## Exact test

```sh
python3 -B checks/metric.py checks/triangle.json
```

Supply [JSON](checks/triangle.json) with `rows` of distances in order `D01, D02, D12`. Decimal numbers and rational strings are accepted. Optional positive `weights` sum to one. Without weights the rows receive equal mass. The [test](checks/metric.py) reports rectangularity, a missing pair when one exists and the covariances. For the example the nonhybrid arms have covariance `−2/9`.

Interpret the test on the full support of exact metric trees. Finite samples can omit atoms. The error bounds do not cover estimated branch lengths or locus-wide rate variation.

## Formalization

[Lean project](lean) · [Challenge](lean/palomar/ThreeBlob/Challenge.lean) · [Solution](lean/palomar/ThreeBlob/Solution.lean) · [Comparator](lean/palomar/ThreeBlob/comparator.json) · [Metadata](lean/palomar/ThreeBlob/formalization.yaml) · [Source archive](palomar-source.zip)

The [verification instructions](VERIFICATION.md) cover the pinned build, declaration and dependency audits, Lean, NanoDa and verified Con-Ron replay, and independent graph and rational tests. The checks are local. [Apache-2.0](LICENSE).
