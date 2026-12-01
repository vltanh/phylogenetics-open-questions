# Palomar handoff — not externally submitted

**Mathematical status:** Partial for `app-spam.1`, exact finite-model theorems proved on paper.
**Formal status:** 23 matching, source-reviewed, **uncompiled** Lean draft targets. No kernel verification or external Palomar submission has taken place.

- Project: `app-spam.1-joint-evidence/lean`.
- Canonical sources: `SpacedBayes/Defs.lean`, `SpacedBayes/Main.lean`.
- Independent challenge: `palomar/SpacedBayes/Challenge.lean`.
- Independent solution: `palomar/SpacedBayes/Solution.lean`.
- Comparator: `palomar/SpacedBayes/comparator.json`.
- Metadata: `palomar/SpacedBayes/formalization.yaml` (official v0.4 schema).
- Pin: Lean/Mathlib `v4.37.0-rc1`, explicit `lake-manifest.json`.
- Axiom-audit text: `scripts/Audit.lean`; not executed.

Run the completed finite tests and static synchronization first:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_targets.py --check
python3 checks/check_metadata.py
python3 checks/build_submission.py
```

Recipient's **unexecuted** formal checks:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
# Invoke Comparator / NanoDa with palomar/SpacedBayes/comparator.json
```

The submission ZIP contains the paper, complete Lean source and independent Challenge/Solution, executable, checks, prior-source audit, and metadata. SHA-256 manifest and archive digest detect changed bytes. Neither successful elaboration nor Comparator/NanoDa acceptance is claimed. No independent human review is claimed.
