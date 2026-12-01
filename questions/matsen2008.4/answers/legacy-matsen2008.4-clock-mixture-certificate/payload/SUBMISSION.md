# Palomar draft submission package

Archive: [`palomar-submission.zip`](palomar-submission.zip). Extract it and use
`matsen2008.4-clock-mixture-certificate/lean` as the project path.

Following the Fischer fixing-taxon reference layout, `lean/palomar/ClockMixture/` contains
an independent Challenge, matching Solution, 12-target Comparator configuration, and official-schema-valid v0.4 metadata. The archive also contains the pinned Lean/Mathlib project, PDF/TeX manuscript, exact checks, an executable certificate example, research ledger, and verification record.

The library and Solution contain no admissions or added axioms. The Challenge intentionally
contains target holes. These are independently source-reviewed **uncompiled drafts**;
Lean elaboration, kernel checking, the axiom audit, Comparator and NanoDa were not executed.
The package is prepared for submission review and has not been sent to Palomar.

## Reproduce completed checks

```sh
python3 checks/verify.py
python3 checks/verify.py --input checks/example.json
python3 checks/verify_sources.py
python3 lean/scripts/sync_palomar.py --check
python3 checks/package.py --check
```

The example uses exactly eleven rational moments: two three-vectors, one two-by-two block,
and one cross moment. Passing excludes the specified crossed clock pair under the manuscript's
model assumptions; failure is inconclusive. The reported positive error radius has a strict endpoint.

## Later formal execution

From `lean/`:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/ClockMixture/comparator.json
```

`SHA256SUMS` covers the payload. The separate ZIP checksum covers the archive. After an intentional
source change, rerun the checks, rebuild the PDF, and run `python3 checks/package.py` to regenerate both.
