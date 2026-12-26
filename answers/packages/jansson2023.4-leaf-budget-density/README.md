# Leaf-budget triplet optimization and densest subhypergraphs

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The common-outgroup threshold theorem requires positive target value. It relates exactly k graph vertices to k+1 selected taxa. Joint compatibility and nonnegative weights are key to identifying optimum with induced support mass. The reduction supplies a hardness comparison, without an optimizer for unrestricted conflicting inputs.

**Question:** `jansson2023.4`, from Jansson–Mampentzidis–Sandhya (2019/2023).
**Partial answer.**

For an arbitrary compatible set of rooted triplets, selecting `k` taxa has
exactly the same objective as selecting `k` vertices of its support hypergraph.
Restricting any compatibility witness achieves the induced hyperedge weight.
Conversely, every weighted 3-uniform hypergraph can be represented by distinct
triplets displayed by one explicitly supplied caterpillar. The correspondence
preserves the budget, every subset's value, and approximation factors.

The common-outgroup restriction `uv|z` is exactly densest `k`-subgraph at leaf
budget `k+1`, with a height-two compatibility witness. This gives
NP-completeness and W[1]-hardness in the leaf budget. It does not assert a
constant-factor inapproximability theorem under `P ≠ NP`.

The original question is broader: optimal approximation guarantees and a
scalable general algorithm remain open. The reduction identifies the
compatible-input difficulty and allows existing densest-subhypergraph solvers
to be used directly. It does not claim those existing algorithms as new.

## Deliverables

- [Five-page paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Exact weighted reference solver](checks/solver.py); its subset enumeration
  is exponential and is clearly marked as such.
- [Lean library](lean/LeafBudget/) and **17 independent Palomar targets**,
  with synchronized Challenge/Solution, pinned dependencies, Comparator
  configuration, official v0.4 metadata, and an axiom-printing script.
- [Research audit](RESEARCH.md), [verification and formal scope](VERIFICATION.md),
  [submission guide](SUBMISSION.md), deterministic archive and checksums.

## Reproduce

Use Python 3.11 or newer. The solver and mathematical checks use the standard
library; bundle validation additionally needs `PyYAML` and `jsonschema`
(`python -m pip install PyYAML jsonschema`).

```sh
python checks/solver.py checks/example.json
python checks/verify.py
python lean/scripts/sync_targets.py --check
python checks/package.py --check
```

The input gives `taxa`, the retained `leaves` count, and triplet rows
`[left, right, out, optional_weight]`. Weights may be rational strings such as
`"7/11"`. The output includes selected taxa, exact score, Newick tree and
a full-taxon compatibility witness. Incompatible inputs are rejected.

## Verification boundary

The Lean sources are complete proofs, without implementation/Solution
admissions or custom axioms.

The formal definitions are actual finite cluster hierarchies and their
displayed triplets. The standard tree/hierarchy representation, BUILD,
classical source complexity theorems, and encoding/runtime analysis remain
cited background. The finite value-preserving constructions and
arbitrary-solution extraction are developed explicitly in source.

Apache-2.0.
