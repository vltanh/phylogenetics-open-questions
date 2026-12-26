# Palomar submission source package

- Project path: `shekhar2018.4-estimated-gene-complexity/lean`
- Independent Challenge: `EstimatedGenes.Challenge`
- Solution: `EstimatedGenes.Solution`
- Configuration: `palomar/EstimatedGenes/comparator.json`
- Metadata: `palomar/EstimatedGenes/formalization.yaml`
- Manuscript: `docs/paper.pdf` and `docs/paper.tex`
- Targets: 14 exactly synchronized core or conditional declarations
- Pin: Lean and Mathlib `v4.37.0-rc1`, with the reference layout's dependency manifest

`submission.zip` contains this one-question directory's sources, manuscript and checks.
`MANIFEST.json` records SHA-256 hashes of every deliverable except itself and the archive.
Generated TeX build clutter is excluded. Rebuild the archive with `python3 checks/package.py`.

## Completed preparation

The independent Challenge imports only Mathlib; its definitions are copied verbatim
from `EstimatedGenes/Defs.lean`. The Solution imports the proof library and never
imports the Challenge. All 14 statement signatures match exactly. There are no
admissions or additional axioms in the source proofs or Solution. The Challenge
intentionally contains one hole for each target.

The draft is **Partial**. The full stochastic pipeline theorem is proved on paper;
the Palomar targets are the precise core and conditional statements listed in
`THEOREM-MAP.md`. Continuous product-measure conditioning, MSC graph construction,
CFN laws, Atteson, countable integration, Hoeffding and tree identification remain
explicit interfaces. No final pipeline guarantee is disguised as a formalized premise.

## Validation

```sh
python3 checks/verify.py
cd lean
python3 scripts/sync_challenge_defs.py --check
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/EstimatedGenes/comparator.json
```

The Python checks and independent proof-source review passed. The Lean, NanoDa and
comparator commands have **not** been run. No kernel verification, Palomar acceptance
or actual submission is claimed.
