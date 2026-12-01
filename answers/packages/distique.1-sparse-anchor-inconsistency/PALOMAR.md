# Palomar package

This package follows `fischer2025-perfect.3-fixing-taxon-extremum`.

- Project path in the repository: `drafts/distique.1-sparse-anchor-inconsistency/lean`. In the extracted archive use `distique.1-sparse-anchor-inconsistency/lean`.
- Challenge: `Distique.Challenge`
- Solution: `Distique.Solution`
- Metadata: `palomar/Distique/formalization.yaml`
- Comparator configuration: `palomar/Distique/comparator.json`
- Targets: 23
- Toolchain: `leanprover/lean4:v4.37.0-rc1`
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`
- Permitted axioms: `propext`, `Quot.sound`, `Classical.choice`

`python3 checks/build_submission.py` creates the deterministic source-and-paper archive under `submission/`, its file manifest and checksum. The archive includes the complete Lean project, both independent specification/solution modules, paper, source ledger and checks.

The definitions are explicitly repeated in Challenge and Solution. Challenge imports only Mathlib; Solution imports the complete proof library. Proof holes are intentional only in Challenge.

The README commands reproduce the pinned build, axiom audit and both Comparator kernel checks.
