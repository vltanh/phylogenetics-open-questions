# Palomar submission package

**Question status: Partial. Formal status: source-reviewed, uncompiled draft.**

Project path: `grindstaff2019.2-sharp-global-pruning/lean`.

- Challenge: `palomar/GlobalPruning/Challenge.lean` (imports only Mathlib; exact definition copy).
- Solution: `palomar/GlobalPruning/Solution.lean` (24 matching targets proved from the library).
- Comparator: `palomar/GlobalPruning/comparator.json`.
- Registry metadata: `palomar/GlobalPruning/formalization.yaml` (v0.4).
- Manuscript: `../docs/paper.pdf` and `../docs/paper.tex`.
- Scope ledger: `../docs/formal-scope.md`.

The source targets do not assume the claimed pruning Lipschitz bound, a path lift, a BHV metric equivalence, or a reconstruction theorem. They use the literal laminar split-coordinate/orthant-path definition of the model. The retained-subcomplex isometry is proved.

## Completed without Lean compilation

```sh
python3 ../checks/verify.py
python3 scripts/sync_challenge_defs.py --check
```

## Required formal checking stage — not yet executed

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/GlobalPruning/comparator.json
```

The enforcing audit permits only `propext`, `Classical.choice`, and `Quot.sound`; it must fail on any extra axiom, including `sorryAx`. Comparator/NanoDa configuration is prospective. The Challenge holes are deliberate placeholders and excluded from proof-admission counts.

Successful source validation does not establish Lean elaboration or kernel verification. Any resulting proof repair must preserve the copied definitions and all target statements, followed by a new synchronization check and formal checking run. No external submission has been made.

## Handoff archive

The reproducible archive is `submission/palomar-package.zip`.
`submission/SHA256SUMS` records each archived source file;
`submission/palomar-package.zip.sha256` records the archive digest.
Run `python3 checks/package.py` from the question directory to regenerate it.
