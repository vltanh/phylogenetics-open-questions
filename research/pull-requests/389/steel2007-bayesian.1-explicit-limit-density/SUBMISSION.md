# Palomar preparation

**The original catalogue question is recorded as resolved in prior literature. This dossier presents a proposed explicit-form refinement, with novelty unconfirmed.** Read the current paper, `LITERATURE.md` and `STATUS.md` for the Susko (2008) attribution and precise claim boundary.

Project path: `steel2007-bayesian.1-explicit-limit-density/lean`.

The independent modules are `StarDensity.Challenge` and `StarDensity.Solution` in `lean/palomar/StarDensity/`. Both import only Mathlib. The Comparator selects **21 targets and 16 copied definitions**. Its configuration and official-v0.4 metadata are in the same directory.

- Lean: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- Metadata: `palomar/StarDensity/formalization.yaml`.
- Comparator configuration: `palomar/StarDensity/comparator.json`.
- Permitted future-check axioms: `propext`, `Quot.sound`, `Classical.choice`.

## Reproducible source checks

Run from this question directory:

```sh
python checks/verify.py
python checks/static_check.py
```

The first command writes `checks/results.json`; the second writes `checks/static-results.json`. The static helper compares the complete target signatures, including their internal let-bindings, against both Solution and library; it compares the definition blocks byte-for-byte; scans for proof placeholders/project axioms; validates the official bundled v0.4 schema; and checks exact dependency pins. These are source checks, not Lean kernel verification. Numerical outputs are approximations without interval certification.

`checks/VERIFICATION.md` records the executed checks and the formal scope. `checks/REPOSITORY_SCREEN.md` preserves the coordinating selection/audit snapshot. The latest source-specific literature assessment is in `LITERATURE.md`.

## Build the review archive

After the final paper and review records are ready:

```sh
python checks/build_submission.py
```

This builds `submission.zip`, `submission.zip.sha256` and **`MANIFEST.sha256`**. The manifest uses uppercase `MANIFEST` consistently. The archive contains one top-level directory named `steel2007-bayesian.1-explicit-limit-density/`, with the manuscript, proof project, checks and provenance. It excludes itself, checksum files, build auxiliaries, dependency caches and Python caches. Fixed ZIP timestamps and sorted paths make the result deterministic. The builder verifies every archived payload byte and checksum. It does not submit anything externally.

## Future kernel and Comparator checks

These commands have **not** been run in this work:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/StarDensity/comparator.json
```

Run the Comparator in its normal sandbox and retain its report. The configuration requests NanoDa; this is not a successful NanoDa run. Resolve any elaboration/API errors before formalization acceptance.

Read `THEOREM_MAP.md` before using the proof sources as evidence. The manuscript's stochastic limit, multivariate change of variables and inverse-function assembly are explicitly outside the current mechanization. No external Palomar submission, kernel acceptance, original-author endorsement or new solution of an unresolved problem is claimed.
