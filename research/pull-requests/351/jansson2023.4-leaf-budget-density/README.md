# Leaf-budget triplet optimization and densest subhypergraphs

**Question:** `jansson2023.4`, from Jansson–Mampentzidis–Sandhya (2019/2023).
**Overall status: Partial. Scoped finite results: Claimed.**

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

The Lean sources are complete proof drafts, without implementation/Solution
admissions or custom axioms. **Lean was not compiled.** Source review and
finite checks do not establish kernel acceptance. Comparator, NanoDa and the
axiom-printing script have not run; no external Palomar submission is claimed.

The formal definitions are actual finite cluster hierarchies and their
displayed triplets. The standard tree/hierarchy representation, BUILD,
classical source complexity theorems, and encoding/runtime analysis remain
cited background. The new finite value-preserving constructions and
arbitrary-solution extraction are developed explicitly in source.

Checks passed for all 20 hypergraphs through four taxa and 258 retained-subset
optima, 5,404 graph/budget cases, and 150 rationally weighted cases with 818
restriction comparisons. The independent binary-tree generator counts all
1,070 labelled trees through six taxa. These are error-detection checks,
not the general proof.

The-Anh Vu-Le directed the work. OpenAI Codex drafted the mathematics,
implementation, manuscript and Lean source. Apache-2.0.
