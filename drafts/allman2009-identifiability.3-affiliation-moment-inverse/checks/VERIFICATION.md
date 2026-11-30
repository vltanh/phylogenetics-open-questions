# Verification record

Date: 29 November 2026 (user timezone).

## Completed

- Coordinating-agent independent review of the finite-sum star/path identity, uniform centered-kernel proof, positive denominators, model scope, and final identifiability statement.
- Separate development/review of the finite atomic argument. The polynomial APIs were checked against the pinned Mathlib source; no Lean elaboration was performed.
- **984 exact-rational assertions** on **40 model fixtures**, including uniform proportions, repeated unequal proportions, both signs of the rate contrast, endpoint edge probabilities and nearly equal rates.
- Independent latent-label enumeration for all six raw motifs and centered wedge/triangle/four-cycle values.
- Independent construction of all **64 probabilities** of a complete four-vertex graph law, checking normalization, strict positivity of the selected fixture, and actual pattern-law motif expectations.
- Exact inverse checks for rate values, support annihilators, group counts and atom multiplicity residue formulas.
- **21** synchronized independent Challenge/Solution target headers and canonical definitions.
- Static proof-library/Solution admission and custom-axiom scans.
- Official `formalization.yaml` v0.4 schema validation.

- Two successful PDFLaTeX passes; all six rendered pages visually inspected. No unresolved references or overfull boxes.
- Deterministic ZIP archive, per-file SHA-256 manifest, and byte-for-byte archive readback checked by `checks/package.py`.
- Offline metadata validation against the official standalone v0.4 schema vendored in `checks/formalization.schema.json`.

## Reproduce the completed non-Lean checks

```sh
python3 checks/verify.py
python3 checks/recover.py checks/example.json
python3 lean/scripts/check_sources.py
python3 checks/package.py
```

## Not run

Lean elaboration or compilation; kernel verification; executable axiom inspection; Palomar Comparator; NanoDa; external Palomar submission or acceptance; human peer review. The package contains source-reviewed proof drafts, not a new machine-verified theorem claim.

Future full verification:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/AffiliationMoments/comparator.json
```

Lean is pinned to `v4.37.0-rc1`; Mathlib is pinned to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Intentional Challenge holes are separate from the complete library and Solution.
