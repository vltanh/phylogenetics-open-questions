# Palomar submission package

This directory follows `fischer2025-perfect.3-fixing-taxon-extremum`: a paper in `docs/`, a pinned Lean project, an independent Challenge, Solution wrappers, comparator metadata, and an axiom audit.

## Entry points

- Manifest: `lean/palomar/ResistanceKalmanson/formalization.yaml`
- Challenge: `lean/palomar/ResistanceKalmanson/Challenge.lean`
- Solution: `lean/palomar/ResistanceKalmanson/Solution.lean`
- Comparator: `lean/palomar/ResistanceKalmanson/comparator.json`
- Audit: `lean/scripts/Audit.lean`
- Paper: `docs/paper.pdf`
- Archive: `palomar_submission.zip`

Challenge and Solution are independent environments. **Do not import the Challenge into the Solution**: both export the same named theorem statements. The Challenge imports Mathlib only and includes a verbatim copy of the shared graph and resistance definitions. Its eleven `sorry` placeholders are intentional. The Solution imports the implementation and fills every exported statement.

## Regenerate and inspect

```sh
python lean/scripts/sync_challenge_defs.py --check
python checks/audit_source.py
python checks/package.py
```

The archive uses fixed timestamps, stores only this question directory, excludes caches and TeX intermediates, and contains a SHA-256 manifest. Source review and exact Python verification have been performed. Lean compilation and the Palomar comparator have not been run; the package explicitly reports this draft status. No external Palomar submission has been made.

For later kernel validation, from `lean/` run:

```sh
lake build
lake env lean scripts/Audit.lean
```

After those checks, run the Palomar comparator using its included JSON configuration. Allowed foundational axioms are exactly `propext`, `Quot.sound`, and `Classical.choice`. The archive is a prepared submission artifact, not evidence that an external service has accepted it.
