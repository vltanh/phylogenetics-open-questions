# Palomar submission packet

**Status: Partial; source-reviewed uncompiled draft.** The packet follows the requested reference layout and is prepared for review. It has not been submitted to or accepted by Palomar.

## Entry points

| Purpose | Path |
|---|---|
| Lean project root | `lean/` |
| Metadata | `lean/palomar/BalancedDeletion/formalization.yaml` |
| Independent challenge | `lean/palomar/BalancedDeletion/Challenge.lean` |
| Solution wrapper | `lean/palomar/BalancedDeletion/Solution.lean` |
| Comparator configuration | `lean/palomar/BalancedDeletion/comparator.json` |
| Full mathematical development | `lean/BalancedDeletion/Main.lean` and imports |
| Paper | `docs/paper.pdf` and `docs/paper.tex` |
| Archive and integrity files | `submission.zip`, `submission-manifest.json`, `submission.sha256` |

The archive contains this question directory's deliverables, preserving relative paths; its Lean project remains under `lean/`. The external manifest lists every archived file with size and SHA-256. Metadata identifies a substantive development, not a wrapper around an unspecified proof. Challenge imports only Mathlib; Solution imports the proof library. The comparator checks 22 theorems and 18 definitions, permits only the three standard Lean axioms, and enables NanoDa.

## Reproduce the checks without Lean compilation

From the question directory:

```sh
python checks/verify.py
python checks/solver.py
python lean/scripts/sync_interfaces.py --check
python checks/audit_package.py
python checks/package.py --check
```

Python 3 is sufficient for the mathematical checks and archive comparison. The metadata validation additionally uses `PyYAML` and `jsonschema`. Rebuild the paper with `latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex` from `docs/`.

## Later kernel and comparator verification

These commands are supplied for a reviewer; they were **not run** in preparing this draft:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

Use the pinned Lean toolchain and Lake manifest. Then pass `palomar/BalancedDeletion/comparator.json` to the supported Comparator/Palomar submission workflow. The packet does not invent a service CLI invocation or claim an external receipt.

## Generator-certificate input

The default `python checks/solver.py` demonstrates the three-site model at `ε=1/2`. To inspect another finite generator, supply a JSON filename. The format is `{"n": 3, "rates": [[7, 0, "1"], ...]}`: each row gives a survivor bitmask, deleted-site index, and exact rational string. Every active `(S,i)` entry must be present, without duplicates, and every listed rate must be nonnegative. Site zero is the least significant bit. The solver returns exact outgoing/incoming balance and a context-change witness when present; its output is not a fitted biological model.

## Authorship and review disclosures

The named repository maintainer directed the task; AI agents developed the draft, code, checks, and packaging. No source author was contacted and no endorsement is implied. The mathematical scope and external finite-CTMC interpretation are recorded in `THEOREM_MAP.md`. The broader question remains Partial, and the Lean source remains uncompiled.
