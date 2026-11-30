# Palomar handoff

## Status: Claimed

The original request is a Dirichlet-based BCA modification with spatially
autocorrelated fragment trees. The explicit prior, stationary marginals,
spatial covariance formula and collapsed scoring provide that construction.
The linkage kernel is credited as prior art; the new scoring collapse and
application are the research contribution. A full inference benchmark,
rapid-mixing proof or species-tree consistency theorem is not part of that
original prior-construction request. This status is a mathematical research
claim, with uncompiled Lean drafts and external review still pending.

This directory is a prepared, **uncompiled** research submission package.
No submission, acceptance or human endorsement is claimed.

- Project path: `ane2011.4-correlated-concordance/lean`
- Challenge: `palomar/CorrelatedConcordance/Challenge.lean`
- Solution: `palomar/CorrelatedConcordance/Solution.lean`
- Configuration: `palomar/CorrelatedConcordance/comparator.json`
- Registry metadata: `palomar/CorrelatedConcordance/formalization.yaml`
- Lean: `v4.37.0-rc1`; Mathlib commit
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

The Challenge imports only Mathlib, independently includes the exact definitions,
and has one deliberate placeholder for each of 24 targets. The Solution imports the
proof library and restates the same headers. Run the source synchronization check
before compiling:

```sh
python scripts/sync_targets.py --check
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/CorrelatedConcordance/comparator.json
```

Only the source synchronization and independent Python checks have run in this
preparation. Compilation, kernel acceptance, runtime axiom checks and Comparator
with NanoDa remain for the submission/verification environment.

The formal scope is the finite refresh-history/coefficient algebra and actual
dense arithmetic-count recurrences. The standard Dirichlet/Beta density and
conjugacy identities, the Python grouping compiler and an MCMC implementation
are outside it; see `docs/SCOPE.md`. These distinctions must be retained in any
external submission description.

## Archive integrity

`submission.zip` contains this complete question directory, including the paper,
checks, pinned Lean project, independent specifications and metadata.
`SUBMISSION_FILES.sha256` lists every payload file; `submission.zip.sha256`
records the archive digest. Verify or regenerate deterministically with:

```sh
python3 checks/package_submission.py --check
python3 checks/package_submission.py
```

These commands neither compile Lean nor contact Palomar. See
`docs/COORDINATOR_REVIEW.md` for the completed review and remaining gates.
