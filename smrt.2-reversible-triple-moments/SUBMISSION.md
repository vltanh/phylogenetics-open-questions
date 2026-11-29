# Palomar submission package

The deterministic `submission.zip` contains the manuscript, full Lean project,
independent Challenge/Solution, metadata, evaluator, checks, provenance and a
SHA-256 payload manifest. It is prepared for review and submission; it has not
been submitted or accepted.

| Field | Value |
| --- | --- |
| Question | `smrt.2` |
| Directory | `smrt.2-reversible-triple-moments` |
| Project path within the archive | `lean` |
| Project path within the repository | `smrt.2-reversible-triple-moments/lean` |
| Challenge | `ReversibleTriples.Challenge` |
| Solution | `ReversibleTriples.Solution` |
| Configuration | `lean/palomar/ReversibleTriples/comparator.json` |
| Registry metadata | `lean/palomar/ReversibleTriples/formalization.yaml` |
| Targets | 15 |
| Current proof status | Source-reviewed, uncompiled |

The package's Challenge imports only Mathlib and contains independent copies of
the definitions and statement signatures. The Solution imports the theorem
library. `lean/scripts/audit_source.py` verifies source agreement and admission
counts; `lean/scripts/Audit.lean` is the prepared, unexecuted strict dependency
audit. Neither static source agreement nor the independent numerical checks
constitutes a successful kernel or Comparator replay.

Rebuild the archive with `python checks/build_submission.py`. Its byte contents
are immediately compared against all source payload files. Generated TeX
temporaries, caches, and the archive itself are excluded from the payload;
the manifest does not hash itself.
