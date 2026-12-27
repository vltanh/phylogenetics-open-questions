# Canonical network inference from sets of rooted weighted trees

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Scope](docs/REPORT.md)

Every realizable finite set of rooted weighted trees has a unique selected funnel-free representative of minimum vertex count for a fixed taxon order. A finite Boolean projection tests signatures before constructing a network. For rational observations the method minimizes symmetric difference over all networks with finite sets of positive real edge lengths, without a supplied bound on vertices, reticulations or hidden lengths.

The inference objective counts missed and extra trees. Tree frequencies and inheritance probabilities are outside the model. The search can be very expensive. Recognizing NELP is coNP-complete even on a binary caterpillar with at most two integer lengths per edge. A pseudopolynomial test returns collision witnesses.

## Selecting a representative

Use tip depths in the fixed taxon order followed by depths of pairwise common ancestors in lexicographic pair order. The root is at depth zero. Supply integers, rational strings or `Fraction` values for exact data.

```python
from checks.canonical import compile_set, fit, global_fit

trees = [(a, b, 0) for a in (1, 2, 3) for b in (1, 2, 3) if (a, b) != (3, 3)]
assert compile_set(trees) is None
assert len(fit(trees).signature) == 6
plan = global_fit(trees)
assert set(plan.signature) == set(trees) | {(3, 3, 0)}
print(plan.network())
```

`compile_set` tests exact realizability. `fit` searches within the observations plus an optional dictionary of extra trees. `global_fit` allows arbitrary predictions and can exhaust memory even on small inputs. Only `plan.network()` decodes the selected option bits. Each triple gives the tail, head and length of an enabled option. Vertex zero is the root. Taxon vertices follow the internal slots.

## Reproduction

Run from the package directory with the pinned Lean toolchain and dependencies, Python 3.10 or later, PyYAML and jsonschema.

```sh
(cd lean && lake build && lake env lean -DwarningAsError=true scripts/OriginalDefinitions.lean)
python3 -B checks/comparator.py
python3 -B checks/check_routes.py
python3 -B checks/audit.py
python3 -B checks/test_canonical.py
python3 -B checks/verify.py
```

The Comparator driver runs the declaration audit and exports the comparison targets for Lean, NanoDa and verified Con-Ron. Challenge contains statement placeholders. The proof library and Solution contain the checked proof terms. [Archive instructions](SUBMISSION.md) describe integrity checks.
