# Palomar draft submission package

Archive: [`palomar-submission.zip`](palomar-submission.zip). Extract it and use
`steel2009.2-gamma-topology-obstructions/lean` as the project path.

The package follows `fischer2025-perfect.3-fixing-taxon-extremum` and supplies:

- `palomar/GammaTopology/Challenge.lean`: independent Mathlib-only statements and canonical definitions;
- `palomar/GammaTopology/Solution.lean`: exact matching statements with supplied proof sources;
- `palomar/GammaTopology/comparator.json`: 17 targets, explicit permitted standard axioms, NanoDa enabled;
- `palomar/GammaTopology/formalization.yaml`: schema-valid v0.4 metadata;
- pinned Lean/Mathlib dependencies, manuscript PDF and TeX, exact checks, and audit scripts.

Paths in this list are relative to `lean/`. The archive includes the full question directory.
`SHA256SUMS` covers the payload; the separate archive checksum covers the ZIP.

## Submission status

Prepared for submission review. The Lean proofs are independently source-reviewed drafts, with no
admissions in the proof library or Solution. The Challenge intentionally leaves its targets open.
Lean elaboration, compilation, kernel checking, the axiom audit, Comparator and NanoDa have not
been executed. The package has not been sent to Palomar and no acceptance is claimed.

## Reproduce checks

From the extracted question directory:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge.py --check
python3 checks/package.py --check
```

From its `lean/` directory, when ready to execute the formal checks:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/GammaTopology/comparator.json
```

After an intentional source change, rerun the source checks, rebuild the manuscript PDF, and run
`python3 checks/package.py` to regenerate the archive and checksums.
