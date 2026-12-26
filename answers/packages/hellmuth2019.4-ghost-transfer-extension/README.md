# HGT ghost-completion extension

**Partial result.** Question `hellmuth2019.4` asks for an HGT extension of event-labelled TreeNet reconciliation.

For every finite observed gene tree, including nonbinary inputs and multiple copies per species, the explicit construction gives a species network with parallel arcs permitted, a valid reconciliation and rational dates. Every hybrid is terminal. If `g` is the number of gene leaves, `t ≥ 1` the number of transfer edges, and `s` the number of species, there are at most `s` hybrid vertices and the reticulation excess is exactly `g + t − s`.

The theorem constructs an actual finite directed multigraph. It proves graph validity, distinct-successor speciation separation, vertical ancestry, transfer incomparability, and contemporary donor/recipient arc overlap. It assumes only a valid rooted event-labelled input satisfying the standard observability conditions. It does not assume a finished host network or reconciliation.

## Files

- `docs/paper.pdf`, `docs/paper.tex`: manuscript and full hand proof.
- `lean/GhostTransfer/`: Lean proofs of the graph construction.
- `lean/palomar/GhostTransfer/`: independent Challenge, Solution, comparator and metadata.
- `checks/construct.py`: executable construction and literal-graph verifier.
- `checks/verify.py`, `checks/verification.json`: small exhaustive and larger nonbinary checks.
- `submission/`: deterministic review archive, hashes and build instructions.

Run `python checks/verify.py`, or `python checks/construct.py checks/example.json`.

## Limits and formal status

The pinned library and Solution pass the Lean build and axiom audit. Local Comparator accepts the Solution against the Challenge with Lean, NanoDa and verified Con-Ron. The formal theorem concerns the finite graph and reconciliation model. Python execution and running time lie outside its scope.

The output permits parallel arcs and arbitrary hybrid indegrees. Dates increase strictly along every arc. Hybrid parents can have different dates. Simple-network construction, parsimony, fixed-host recognition and statistical inference remain open.
