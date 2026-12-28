# Palomar preparation

This dossier gives an independent joint-density derivation and verified analytic Lean supplement. See `LITERATURE.md` for the exact scope of Steel's SC1 update and the unresolved comparison with Susko (2008).

The Lean project is in `lean/`.

The independent modules are `StarDensity.Challenge` and `StarDensity.Solution` in `lean/palomar/StarDensity/`. Both import only Mathlib. Comparator checks **21 theorem targets**. Both modules supply the same **16 fixed definitions**, whose equality is checked by the source audit. Its configuration and official-v0.4 metadata are in the same directory.

- Lean: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- Metadata: `palomar/StarDensity/formalization.yaml`.
- Comparator configuration: `palomar/StarDensity/comparator.json`.
- Permitted axioms: `propext`, `Quot.sound`, `Classical.choice`.

## Reproducible source checks

Run from this question directory:

```sh
python checks/verify.py
python checks/static_check.py
```

The first command writes `checks/results.json`; the second writes `checks/static-results.json`. The static helper compares the complete target signatures, including their internal let-bindings, against both Solution and library; it compares the definition blocks byte-for-byte; scans for proof placeholders/project axioms; validates the official bundled v0.4 schema; and checks exact dependency pins. The numerical outputs are floating-point approximations.

`checks/VERIFICATION.md` records the executed checks and the formal scope. `checks/REPOSITORY_SCREEN.md` preserves the coordinating selection/audit snapshot. The latest source-specific literature assessment is in `LITERATURE.md`.

## Build the review archive

After the final paper and review records are ready:

```sh
python checks/build_submission.py
```

This builds `submission.zip`, `submission.zip.sha256` and **`MANIFEST.sha256`**. The manifest uses uppercase `MANIFEST` consistently. The archive contains one top-level directory named `steel2007-bayesian.1-explicit-limit-density/`, with the manuscript, proof project, checks and provenance. It excludes itself, checksum files, build auxiliaries, dependency caches and Python caches. Fixed ZIP timestamps and sorted paths make the result deterministic. The builder verifies every archived payload byte and checksum. It does not submit anything externally.

## Lean and Comparator checks

With the pinned dependency cache available, run the build and axiom audit:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

The full pinned build and all 21 target axiom checks passed. The whole-library audit checked 190 declarations and found only `propext`, `Quot.sound`, and `Classical.choice`. The shipped Comparator configuration passed all 21 theorem targets under both Lean and NanoDa on 1 December 2026.

See `THEOREM_MAP.md` for the exact formal scope. The manuscript's stochastic limit, multivariate change of variables and inverse-function assembly remain outside Lean.
