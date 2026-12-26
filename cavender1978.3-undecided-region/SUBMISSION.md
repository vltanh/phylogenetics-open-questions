# Palomar handoff

**Status: Partial; Lean source-reviewed and uncompiled.** This archive is prepared for validation/submission. Nothing has been submitted externally.

The archive follows the `fischer2025-perfect.3-fixing-taxon-extremum` layout. Its project path is:

```text
cavender1978.3-undecided-region/lean
```

The toolchain is `leanprover/lean4:v4.37.0-rc1`; Mathlib is pinned by the included manifest. The independent Challenge imports only Mathlib and defines its own transparent model and statistical objects. Solution copies those definitions and proves the 24 identical statements from the production proof library. The comparator requests all 39 shared definitions, the 24 theorems, the standard axiom whitelist and NanoDa.

## Validation commands for the recipient

These commands are supplied for later execution; they were **not** run during preparation:

```bash
cd cavender1978.3-undecided-region/lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/QuartetDesign/comparator.json
```

The enforcing axiom audit imports every production module and Solution, excluding Challenge. It rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`. An uncompiled source draft may still need elaboration fixes; no successful replay is asserted.

## Content and integrity

- `docs/paper.pdf` and `docs/paper.tex`: complete manuscript.
- `lean/`: definitions, proof drafts, pinned project, Challenge/Solution, comparator and official-v0.4 metadata.
- `checks/`: exact arithmetic, an uncapped rational simplex reference solver, independently replayable primal/dual fixtures, offline official metadata schema and package checker.
- `MANIFEST.sha256`: hashes of every source/deliverable included in the archive except the manifest itself.
- `submission.zip.sha256`: checksum of the reproducible ZIP.

Rebuild without compiling Lean:

```bash
python checks/verify.py
python checks/design.py --n 2 --m 2 --alpha 1/20 --out checks/certificate-n2-m2.json
python checks/build_submission.py
python checks/audit_package.py
```

The `grid_design_sandwich` theorem verifies a grid-optimal input. It does not claim that Lean implements rational optimization. Finite multinomial counting, standard rational-LP existence/complexity, and the unnumbered continuity observations are clearly separated in the manuscript and theorem map.
