# Resolving hybridization cycles from gene distances

The [manuscript](docs/paper.pdf) addresses brooqs.5 for binary, dated, level-one cycles with at least four labeled components. The triple method identifies the hybrid, the root-side label when present, and both directed paths without an input cyclic order. When a rooted tree of blobs is supplied, each eligible cycle can be resolved locally by excluding its known root-side component. A direct source-to-hybrid arc is allowed even when the source is a suppressed root.

At each locus, take one contemporaneous representative per component. Use half the path distance between leaves in a weighted gene tree with a common clock. The triple method allows iid, strictly increasing time transformations shared within each locus and independent of parental choices and genealogies. An arbitrary positive locus-wide speed is one example. Correctness needs positive branch durations, coalescence rates and inheritance probabilities. The finite bound needs the separation margins in the paper and controls bounded errors in the triple scores plus a budget of corrupted loci. A wrong nearest pair generally consumes that budget. Inferring the skeleton, general lineage-specific clock distortion and errors from sequence-based gene estimation are outside the guarantee.

## Using the triple estimator

The [Python implementation](checks/triples.py) uses the standard library. Each input row maps unordered pairs of labels to nonnegative finite half-distances. Choose the score scale before sampling. Labels can be strings or integers. Their order only indexes the arrays.

```python
from sys import path
path.insert(0, "checks")
from cutoff import pair
from triples import evidence, paths, scan

labels = ["A", "B", "C", "D"]
rows = []
for closest in [pair("C", "D"), pair("B", "D")]:
    rows.append({pair(u, v): 12 if "A" in (u, v) else
                 (2 if pair(u, v) == closest else 7)
                 for i, u in enumerate(labels) for v in labels[i+1:]})
result = scan(labels, evidence(labels, rows, scale=5), eta=0.001)
assert result == ({"D"}, {"A"}, set())
assert {tuple(s) for s in paths(labels, result)} == {("B",), ("C",)}
```

This illustrates the decision rule on constructed rows. For a statistical tolerance see Theorem 9. The result contains the proposed hybrids, labels missing from all reporting triples and the ordered pairs of older and younger vertices on the same side. Empty hybrid proposals mean abstention. Conflicting proposals and inconsistent orders should be treated as failure. The root-side interpretation of a missing label requires a complete scan and the stated separation. If the root-side component is already excluded from the input, the missing set should be empty. A tie for the closest pair contributes zeros and counts as a corrupted observation. Include slack for arithmetic error in floating-point comparisons near ties.

## Endpoint method

The [cutoff decoder](checks/cutoff.py) uses the circular order and pairwise support endpoints. Its root-side interpretation requires a labeled source or ordinary vertices on both paths. A suppressed root that directly parents the hybrid has the same cutoffs as a cycle with a labeled source. The trimmed estimator requires calibrated distances or a strictly positive lower endpoint of the rate distribution. The ratio theorem for general positive rates is an identification statement about marginal laws.

## Verification

```sh
python -B checks/verify.py
python -B checks/check_triples.py
cd lean
lake build
lake env lean scripts/Audit.lean
cd ..
python3 -B checks/comparator.py
python3 -B checks/package_submission.py
```

The cutoff checks use parental trees, simulated genealogies and exact arithmetic for the probability identities. The triple checks compare path recovery against explicit parental trees using analytic means, perturbed means, changing clock and population rates, and iid exponential clocks with contaminated loci. The [proof map](docs/FORMALIZATION.md) specifies the mathematical inputs, manuscript deductions and audit scope.

* [TeX source](docs/paper.tex) and [source crosswalk](SOURCE_AUDIT.md)
* [Lean theorems](lean/HybridCutoff/Main.lean), [Comparator configuration](lean/palomar/HybridCutoff/comparator.json) and [alignment](lean/palomar/HybridCutoff/formalization.yaml)
* [Source archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)
