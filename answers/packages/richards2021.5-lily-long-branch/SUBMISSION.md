# Palomar submission package

The pinned Lean build passed, and all 39 Solution targets passed the axiom audit. The following record describes the initial source review.

**Status: Claimed** for the sufficient Lily-Q failure criterion in [STATUS.md](STATUS.md). Prepared 29 November 2026; not submitted.

## Payload

The archive contains the paper PDF and TeX, complete Lean proof library, independent Challenge and Solution, comparator configuration, formalization v0.4 metadata, pinned Lean/Mathlib dependency lockfiles, source/proof scope notes, exact checkers, interval endpoints, and review records. The coordinator builds the deterministic final archive and SHA256 manifest after review.

| Item | Path |
|---|---|
| Paper | `docs/paper.pdf`, `docs/paper.tex` |
| Formal boundary and theorem map | `docs/FORMAL_SCOPE.md` |
| Primary-source conventions | `docs/SOURCE_NOTES.md` |
| Library | `lean/LilyLongBranch/` |
| Challenge | `lean/palomar/LilyLongBranch/Challenge.lean` |
| Solution | `lean/palomar/LilyLongBranch/Solution.lean` |
| Comparator configuration | `lean/palomar/LilyLongBranch/comparator.json` |
| Metadata | `lean/palomar/LilyLongBranch/formalization.yaml` |
| Dependency pins | `lean/lean-toolchain`, `lean/lake-manifest.json` |
| Exact and supplementary checks | `checks/verify.py`, `checks/results.json` |
| Moderate rational interval witness | `checks/certify.py`, `checks/interval-results.json` |

## Reproduce without compiling Lean

Run from the question directory:

```sh
python checks/verify.py
python checks/certify.py
python lean/scripts/sync_targets.py --check
```

The last command compares 39 independent statements, copied definitions, dependency pins and admission scans. The Challenge deliberately has 39 `sorry` placeholders. The library and Solution have none. The permitted-axiom configuration lists only `propext`, `Classical.choice` and `Quot.sound`; actual dependency auditing is pending. Source review does not establish Lean elaboration or kernel acceptance.

The dependency lock pins Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and Lean `v4.37.0-rc1`. After a separate authorized compilation, `lean/scripts/Audit.lean` supplies runtime axiom-audit commands. No Lean, Comparator or NanoDa execution was performed while preparing this package.

## Claim and implementation boundary

The candidate law is the published 2021 MSC–Yule defining integral, using independent waits of rates `4β,3β,2β`. The result does not assert equality with every inconsistent expanded appendix expression or validate a released Lily executable. Both the natural age recipe and the literal repeated-index beta formula are handled. The proof targets are conditional analytic certificates whose stochastic identifications are fully set out in the manuscript and formal-scope document; no final inconsistency conclusion is assumed.

NumPy and SciPy reproduce all checks; PyYAML/jsonschema validate metadata. `checks/package_submission.py` builds or audits the deterministic archive without compiling or submitting anything.
