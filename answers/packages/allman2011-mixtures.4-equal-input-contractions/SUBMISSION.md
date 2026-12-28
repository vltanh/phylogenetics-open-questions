# Palomar draft submission package

Archive: [`palomar-submission.zip`](palomar-submission.zip). Extract it and use
`allman2011-mixtures.4-equal-input-contractions/lean` as the project path.

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`. The directory
`lean/palomar/EqualInputContractions/` contains:

- `Challenge.lean`: independent Mathlib-only statements and canonical definitions;
- `Solution.lean`: the same 13 statements with supplied proof sources;
- `comparator.json`: target/definition matching, standard permitted axioms, NanoDa enabled;
- `formalization.yaml`: official-schema-valid v0.4 metadata.

Pinned dependencies, the PDF/TeX manuscript, exact tests, source audits, research ledger, and verification record are included. `SHA256SUMS` covers the payload; the separate archive checksum covers the ZIP.

## Status

Prepared for submission review. The proof library and Solution have no admissions or new axioms;
only Challenge targets are intentionally unproved. Independent agents reviewed the proof sources.
The pinned Lean build and standard-axiom audit passed. Lean, NanoDa and verified con-ron accepted all thirteen Solution targets through Comparator.
No package has been sent to Palomar, and no acceptance is claimed.

## Reproduce checks

From the question directory:

```sh
python3 checks/verify.py
python3 lean/scripts/check_sources.py
python3 lean/scripts/sync_challenge_defs.py --check
python3 checks/package.py --check
```

From `lean/`, reproduce the formal checks.

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/EqualInputContractions/comparator.json
```

After an intentional source change, rerun the checks, rebuild the manuscript PDF, and run
`python3 checks/package.py` to regenerate the archive and checksums.
