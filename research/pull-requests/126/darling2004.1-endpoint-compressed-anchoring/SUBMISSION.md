# Palomar handoff

This is a prepared, **uncompiled** formalization package, not an external submission or acceptance.

| Item | Location |
|---|---|
| Project path | `darling2004.1-endpoint-compressed-anchoring/lean` |
| Toolchain | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib revision | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| Metadata | `lean/palomar/EndpointAnchoring/formalization.yaml` |
| Comparator configuration | `lean/palomar/EndpointAnchoring/comparator.json` |
| Challenge | `lean/palomar/EndpointAnchoring/Challenge.lean` |
| Solution | `lean/palomar/EndpointAnchoring/Solution.lean` |
| Source proof library | `lean/EndpointAnchoring/` |
| Paper | `docs/paper.pdf` and `docs/paper.tex` |
| Archive and hashes | `submission.tar.gz`, `submission.sha256`, `manifest.sha256` |

The Challenge imports only Mathlib and has 22 deliberate statement holes. Definitions are copied exactly from the concrete model. The Solution contains the complete proof-source replay in the Challenge namespace, with no admissions. Comparator is configured to permit only `propext`, `Quot.sound`, and `Classical.choice`; this is a configured policy, not a claim that an executed axiom audit has already confirmed dependencies.

## Before submitting

Use the eventual PR's immutable commit SHA as the source revision. The commands below are for the repository checkout, where the archive and external checksum are present. To inspect an extracted archive separately, run `sha256sum -c manifest.sha256` in its extraction directory. Run the Lean commands when compilation and the external validation tools are available:

```sh
python lean/scripts/sync_challenge_defs.py --check
python checks/verify.py
python checks/package.py --check
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/EndpointAnchoring/comparator.json
```

The first three local checks have been run. The Lean commands and Comparator have **not** been run. No actual Palomar upload is authorized by this file or claimed to have occurred. The configured independent checker is NanoDa, also not yet run.

## Formal scope to retain in the submission

The new endpoint-compression theorem is proved for the concrete signed-order block-cover model. The standard equivalence to maximal LCB components is credited mathematical background, with the signed-score coarsening lemma formalized separately. Dynamic-programming correctness is expressed as the recurrence and uniqueness of its table; Python refinement, machine-cost semantics, and the external split-interval approximation algorithm are outside the formalization. `THEOREM_MAP.md` records the exact boundaries.

## Rebuilding this handoff

```sh
python lean/scripts/sync_challenge_defs.py
python checks/package.py
python checks/package.py --check
```

The archive stores files with deterministic metadata and contains a payload manifest. Rebuild after any source, manuscript, or review-note change. It excludes the archive itself, its external checksum, TeX temporaries, Python caches, and local rendering images.
