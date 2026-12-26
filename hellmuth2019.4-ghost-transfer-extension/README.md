# HGT ghost-completion extension

**Problem status: Partial.** Question `hellmuth2019.4` asks for an HGT extension of event-labelled TreeNet reconciliation.

For every finite observed gene tree, including nonbinary inputs and multiple copies per species, the explicit construction gives a species network with parallel arcs permitted, a valid reconciliation and rational dates. Every hybrid is terminal. If `g` is the number of gene leaves, `t ≥ 1` the number of transfer edges, and `s` the number of species, there are at most `s` hybrid vertices and the reticulation excess is exactly `g + t − s`.

The theorem constructs an actual finite directed multigraph. It proves graph validity, distinct-successor speciation separation, vertical ancestry, transfer incomparability, and contemporary donor/recipient arc overlap. It assumes only a valid rooted event-labelled input satisfying the standard observability conditions. It does not assume a finished host network or reconciliation.

## Files

- `docs/paper.pdf`, `docs/paper.tex`: manuscript and full hand proof.
- `lean/GhostTransfer/`: complete Lean proof drafts and actual graph construction.
- `lean/palomar/GhostTransfer/`: independent Challenge, Solution, comparator and metadata.
- `checks/construct.py`: executable construction and literal-graph verifier.
- `checks/verify.py`, `checks/verification.json`: small exhaustive and larger nonbinary checks.
- `submission/`: deterministic review archive, hashes and build instructions.

Run `python checks/verify.py`, or `python checks/construct.py checks/example.json`.

## Limits and formal status

**Lean is source-reviewed and uncompiled.** No compiler/kernel, Comparator or NanoDa execution is claimed. The Challenge intentionally contains holes; the Solution and proof library contain none. The formal target matches the paper's finite graph and reconciliation model. Python operational semantics and runtime are outside the formal scope.

The output may have parallel arcs and high indegrees, exactly as allowed by the source's general network definition. The strictly dated DAG convention is explicit; this does not assert the different temporal-network convention of equal hybrid-parent dates. Simple-network construction, parsimony, fixed-host recognition and statistical inference remain open. No external submission or acceptance has occurred.
