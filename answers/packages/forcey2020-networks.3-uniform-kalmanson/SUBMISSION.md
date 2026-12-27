# Palomar submission package

The repository project path is `answers/packages/forcey2020-networks.3-uniform-kalmanson/lean`. The standalone archive uses `lean/` as its project path.

## Entry points

- Manifest: `lean/palomar/ResistanceKalmanson/formalization.yaml`
- Challenge: `lean/palomar/ResistanceKalmanson/Challenge.lean`
- Solution: `lean/palomar/ResistanceKalmanson/Solution.lean`
- Comparator: `lean/palomar/ResistanceKalmanson/comparator.json`
- Audit: `lean/scripts/Audit.lean`
- Paper: `docs/paper.pdf`
- Archive: `palomar_submission.zip`

The Challenge imports only Mathlib and includes the shared graph and resistance definitions with intentional proof placeholders. The Solution imports the implementation and proves the same statements.

## Regenerate and inspect

```sh
python lean/scripts/sync_challenge_defs.py --check
python checks/audit_source.py
python checks/package.py
```

The archive uses fixed timestamps, stores only this question directory, excludes caches and TeX intermediates, and contains a SHA-256 manifest. The [verification record](VERIFICATION.md) gives the scope of the build and kernel checks.

Run the Lean checks from `lean/`.

```sh
lake build
lake env lean scripts/Audit.lean
PATH="$(dirname "$(elan which lean)"):$PATH" lake env lake comparator --config=palomar/ResistanceKalmanson/comparator.json
```

The audit allows `propext`, `Quot.sound`, and `Classical.choice`. The archived draft originated at [PR #266, revision `544ad23d2fa0002e1ec40ce3bcf49d93c2861a25`](https://github.com/vltanh/phylogenetics-open-questions/tree/544ad23d2fa0002e1ec40ce3bcf49d93c2861a25).
