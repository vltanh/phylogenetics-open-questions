# Submission coordinates

Repository: `https://github.com/vltanh/phylogenetics-open-questions`

Project path: `gilks2011.1-nj-error-propagation/lean`

Configuration: `palomar/NJError/comparator.json`

Metadata: `palomar/NJError/formalization.yaml`

Challenge: `NJError.Challenge`; Solution: `NJError.Solution`.

Use the final immutable integration commit from the PR; `git rev-parse HEAD` identifies that revision in its checkout.

## Status and scope

There are 29 matching targets. Exact active-forest checks, independent mathematical review, static interfaces, and v0.4 metadata validation passed. The pinned Lake build and declaration axiom audit passed. Sandboxed Comparator accepted all 29 targets with Lean and NanoDa.

The formal targets prove the NJ recurrence and labelled coefficient expansion, sharp norm and energy bounds, covariance quadratic-form envelope and witness, shape formulas, and exact stepwise criterion. The paper justifies the distinct original-pair indexing and finite-moment interpretation. The statistical results require a history fixed independently of the errors. The full NJ selection loop, selected-history inference, and topology recovery are not formalized or settled.

## Commands for the verification environment

Run from the project directory in a configured Lean/Palomar environment:

```sh
python scripts/check_package.py
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/NJError/comparator.json
```

Challenge contains copied theorem-free definitions and deliberate target holes. Solution imports the proof library and proves the same statements. Keep the two alternatives in separate theorem environments; do not import both into one file. The repository pins the reference layout's toolchain and exact Mathlib dependency manifest.
