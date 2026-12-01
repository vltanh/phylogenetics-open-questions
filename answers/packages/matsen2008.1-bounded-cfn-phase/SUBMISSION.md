# Prepared Palomar submission

**Question:** `matsen2008.1`

**Catalogue status:** Partial

**Result status:** Claimed scoped theorem; source-reviewed uncompiled proof draft

**Prepared:** November 29, 2026

**Submission status:** Prepared locally; not submitted or accepted

This package follows the directory arrangement of `fischer2025-perfect.3-fixing-taxon-extremum`, without importing that project's mathematical results or its verification claims.

## Paths

| Item | Path from this directory |
| --- | --- |
| Project | `lean/` |
| Challenge | `lean/palomar/BoundedCFN/Challenge.lean` |
| Solution | `lean/palomar/BoundedCFN/Solution.lean` |
| Comparator config | `lean/palomar/BoundedCFN/comparator.json` |
| Metadata | `lean/palomar/BoundedCFN/formalization.yaml` |
| Paper | `docs/paper.pdf` |
| Numbered-result ledger | `lean/scripts/TARGETS.json` |
| Unexecuted axiom audit | `lean/scripts/Audit.lean` |

A repository-based submission names `matsen2008.1-bounded-cfn-phase/lean` as the project path. The ZIP contains this question directory as its top-level directory. There are fourteen selected targets. The Challenge imports only `BoundedCFN.Defs`; the Solution imports `BoundedCFN.Main`. Both use identical target headers.

## Preflight

Run the performed checks with the commands in the README. The recorded metadata passes the official formalization.yaml v0.4 schema. The deterministic archive and manifest can be reproduced and checked with:

```sh
python3 checks/package.py
python3 checks/package.py --check
```

`MANIFEST.sha256` covers the entire included payload. `submission.sha256` covers `submission.zip`. The external `SUBMISSION.json` records the resulting archive digest and paths; it is excluded from the ZIP to avoid a circular hash.

## Formal checks still to run

Use the pinned Lean/Mathlib environment, then run:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/BoundedCFN/comparator.json
```

Comparator requires its own installed tooling and sandbox support. NanoDa is enabled in the configuration. Neither was executed here. Resolve any elaboration issues, review the printed axiom dependencies, and record actual tool output before describing the package as kernel-verified.

The draft paper and source proofs claim the same finite-band quartet result. This submission does not claim a general random-tree theorem, a biological prevalence estimate, or an end-to-end formal refinement of the certificate generator.
