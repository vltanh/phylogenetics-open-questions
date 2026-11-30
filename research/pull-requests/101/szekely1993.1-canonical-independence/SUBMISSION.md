# Palomar submission package

## Submission inputs

- Repository: `https://github.com/vltanh/phylogenetics-open-questions`.
- Branch: `research/algebraic-canonical-independence`.
- Project path: `szekely1993.1-canonical-independence/lean`.
- Challenge: `CanonicalIndependence.Challenge`.
- Solution: `CanonicalIndependence.Solution`.
- Comparator configuration: `palomar/CanonicalIndependence/comparator.json`.
- Metadata: `palomar/CanonicalIndependence/formalization.yaml`, schema version `v0.4`.
- Paper: `../docs/paper.pdf`; LaTeX source: `../docs/paper.tex`.
- Challenge target count: 12.

## Pins

- Lean: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib revision: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` (tag `v4.37.0-rc1`).
- The complete dependency closure is recorded in `lake-manifest.json`.
- Comparator permits only `propext`, `Quot.sound`, and `Classical.choice` and enables NanoDa.

## Verification already performed

Mathematical review, comparison with the primary source, Lean API/source review, exact integer/rational/finite-field computations, and static package checks. The PDF was built and all five pages visually inspected. See `README.md` and `checks/results.json`.

No Lean compiler, kernel, axiom audit, Comparator or NanoDa run has occurred. The source has no new axioms or proof placeholders outside the deliberately independent Challenge. This is a submission-ready file layout containing an uncompiled proof draft; it has not been submitted or accepted.

## Pending verification commands

Run from the project path above in an environment with the pinned toolchain:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
python3 scripts/check_package.py
lake env lake comparator --config=palomar/CanonicalIndependence/comparator.json
```

Comparator may require `bubblewrap`. Do not report a successful verifier run until the commands finish successfully. The metadata labels each aligned statement `proof-draft-uncompiled`; a complete proof script is supplied, and elaboration remains pending.

## Independence of the Challenge

Challenge imports only Mathlib. Definitions between the shared markers are copied byte-for-byte from `CanonicalIndependence/Defs.lean`. Its target statements are repeated unchanged in Solution, which imports the actual proof library. No Solution import occurs in Challenge, and no proof of a target is hidden in shared definitions.
