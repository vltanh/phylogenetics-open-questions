# Inferring NANUQ quartets from aligned sequences with finite-sample guarantees

The [paper](docs/paper.pdf) addresses `nanuq.6` from the [variants of NANUQ](https://doi.org/10.1186/s13015-019-0159-2). The result is **Claimed** for inferring quartet classes from sequences while keeping NANUQ's distance. The proof applies to rooted binary level-one networks with at least four taxa.

* Pairwise frequency tables and their traces give simultaneous confidence sets from independent alignment blocks. Coverage uses the weak population conditions in the paper. Consistency requires strict separation. The interpretation under the [ultrametric coalescent](https://doi.org/10.1007/s00285-022-01734-2) uses published population results.
* Polarized binary markers have a separate single-change model with known asymmetric reading errors. The signal criterion follows from its observation law.
* Local rooted pair supports determine all the quartet classes. Correct calls give the exact network distance, Neighbor-Net weights and the frontier conclusion of NANUQ Theorem 34 through the [pinned Lean library](https://github.com/formal-phylogenetics/lean4-nanuq/tree/77547226704aebc0654c8eb269e627c98b71276f).

## Use the estimator

Run `python3 -B checks/infer.py input.json` with one JSON object. Taxon order fixes the order of symbols in each column. Probabilities can be fractions in strings. The default failure level is `"1/20"`.

```json
{"taxa":["a","b","c","d"],"alphabet":"ACGT","blocks":[["ACGT","ACGA"],["AGGT"]],"alpha":"1/20"}
```

Each block has equal weight and its columns share that weight equally. Supply the alphabet of possible states, including unobserved ones. For independent polarized markers use the following format, where `u` and `v` give false positive and false negative rates in taxon order.

```json
{"taxa":["a","b","c","d"],"markers":["1100","1010","1110"],"u":[0,0,0,0],"v":["1/10",0,0,0]}
```

These examples illustrate the formats. With little data the simultaneous sets can contain every resolved class. The output reports a conservative rational radius, a point call and a set of possible classes for each quartet, and the point distance matrix in taxon order. A cycle lists its opposite pairs. A star signals an unresolved point call. The implementation stops at the distance. The graph theorem in Lean covers subsequent NANUQ steps. A fixed failure level provides finite-sample bounds. The consistency theorems use a shrinking radius with vanishing risk.

## Verification and scope

[Scope and assumptions](docs/REPORT.md) · [Paper source](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Lean](LEAN.md) · [Checks](docs/VERIFICATION.md) · [Credits](docs/CREDITS.md)

```sh
python3 -B checks/verify.py
python3 -B checks/catalogue.py
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
cd ..
python3 -B checks/comparator.py
```

The [Comparator configuration](lean/palomar/SequenceQuartets/comparator.json) gives the independent targets. The [formalization metadata](lean/palomar/SequenceQuartets/formalization.yaml) records the assumptions, source locations and verification scope.
