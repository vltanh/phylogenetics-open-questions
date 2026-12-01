# Submission coordinates

Repository: `https://github.com/vltanh/phylogenetics-open-questions`

Project path: `holder2008.1-loss-threshold-dichotomy/lean`

Configuration: `palomar/LossThreshold/comparator.json`

Metadata: `palomar/LossThreshold/formalization.yaml`

Challenge: `LossThreshold.Challenge`; Solution: `LossThreshold.Solution`.

Use the final immutable integration commit from the PR; `git rev-parse HEAD` identifies that revision in its checkout.

## Status and scope

There are 18 matching targets. Exact graph/tree checks, source review, static interfaces, and v0.4 metadata validation passed. No Lean compilation, elaborated axiom audit, Comparator, NanoDa, or external submission has run.

The complete fixed-penalty NP-completeness result is a paper proof. The formal targets cover actual expected loss, majority compatibility, graph/clade encoding, cycle-cover arithmetic, domination under refinements, optimizer extraction, endpoint/path bounds, cyclic dilution, and the centroid conversion. The concrete subdivision/color-map instantiation, path-attainment assembly, binary-tree construction wrapper, and complexity-class infrastructure remain paper-level steps.

## Commands for the verification environment

Run from the project directory in a configured Lean/Palomar environment:

```sh
python scripts/check_package.py
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/LossThreshold/comparator.json
```

Challenge imports only theorem-free definition modules. Solution imports the proof library and proves the same statements. Only Challenge contains intentional target holes. Keep the two alternatives in separate theorem environments; do not import both into one file. The repository pins the reference layout's toolchain and exact Mathlib dependency manifest.
