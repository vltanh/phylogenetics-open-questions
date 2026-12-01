# Palomar handoff

Result status: **Partial** for catalogue question `allman2009-identifiability.3`; claimed strict finite reconstruction for the explicitly stated positive binary affiliation class.

- Project directory: `allman2009-identifiability.3-affiliation-moment-inverse/lean`
- Challenge: `palomar/AffiliationMoments/Challenge.lean`
- Solution: `palomar/AffiliationMoments/Solution.lean`
- Comparator: `palomar/AffiliationMoments/comparator.json`
- Registry metadata: `palomar/AffiliationMoments/formalization.yaml`
- Paper: `docs/paper.pdf`; editable source `docs/paper.tex`
- Independent exact checks: `checks/verify.py`
- Source synchronization/admission checks: `lean/scripts/check_sources.py`
- Future enforcing axiom audit: `lean/scripts/Audit.lean`

The 21 targets have independent canonical definitions and matching complete proof-script drafts. The package has been prepared for submission review. Lean elaboration, compilation, kernel replay, runtime axiom audits, Comparator and NanoDa were not run. No external submission or acceptance is claimed.

Future full replay:

```sh
cd allman2009-identifiability.3-affiliation-moment-inverse/lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/AffiliationMoments/comparator.json
```

`submission.zip` contains the complete reviewed package, including the six-page rendered paper. `SHA256SUMS` records each payload file and `submission.zip.sha256` records the archive digest. Run `python3 checks/package.py` from this directory to repeat the non-Lean checks and reproduce the archive from the checked-in bytes. The archive has fixed entry timestamps and permissions. Use the immutable Git commit recorded in the PR when submitting or comparing a later replay.
