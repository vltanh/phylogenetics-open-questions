# Submission coordinates

Repository: `https://github.com/vltanh/phylogenetics-open-questions`

Project path: `roch2021.1-critical-fitch-reconstruction/lean`

Configuration: `palomar/CriticalFitch/comparator.json`

Metadata: `palomar/CriticalFitch/formalization.yaml`

Challenge: `CriticalFitch.Challenge`; Solution: `CriticalFitch.Solution`.

Use the immutable integration commit when submitting; obtain it with `git rev-parse HEAD`. No commit identifier is invented before integration.

## Verification status

The mathematical arguments were reviewed by two agents. Exact symbolic identities, rational cutset computations, direct integration over actual CFN edge flips, and static statement/definition checks passed. The pinned Lake build and elaborated axiom audit passed. Comparator accepted all 13 targets in both the Lean and NanoDa kernels. Palomar submission is pending.

The main result is a genuine stochastic-model construction: the definitions implement the binary symmetric channel and the actual three-outcome Fitch combination. It establishes arbitrary accuracy at weighted branching value exactly 3/2, uniformly over all finite cutsets. The strictly subcritical necessity question remains open.

## Machine verification commands

Run from this Lean project directory in a configured Lean/Palomar environment:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/CriticalFitch/comparator.json
```

Only the independent Challenge contains deliberate holes. Its theorem-free definitions are copied from the library, and it imports Mathlib alone. Check the 13 target interfaces and all proof sources with:

```sh
python3 scripts/check_package.py
```

The Challenge and Solution are alternatives, not modules intended to be imported into one environment. The Solution imports the proof library; the Challenge does not.
