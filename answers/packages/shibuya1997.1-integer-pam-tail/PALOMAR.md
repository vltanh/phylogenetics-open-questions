# Palomar submission preparation

- Project directory: `lean/`.
- Independent Challenge: `lean/palomar/IntegerPAM/Challenge.lean`.
- Solution: `lean/palomar/IntegerPAM/Solution.lean`.
- Comparator configuration: `lean/palomar/IntegerPAM/comparator.json`.
- Metadata: `lean/palomar/IntegerPAM/formalization.yaml` (schema v0.4).
- Manuscript: `docs/paper.pdf` and `docs/paper.tex`.
- Toolchain: `leanprover/lean4:v4.37.0-rc1`.
- Locked Mathlib commit: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

The Challenge imports only Mathlib and repeats 27 mathematical definitions,
including the actual spectral matrices, coefficient certificates and literal
alignment witness. It contains 20 deliberate theorem placeholders. The Solution
uses exactly matching theorem signatures and imports the completed library proof
drafts. No proof-development file or Solution contains an admitted source proof
or new axiom declaration. `sync_challenge.py --check` checks the isolated definitions
and exact signatures without a Lean build.

## Review status and downstream verification

This is a mathematically and statically reviewed **uncompiled draft**. No claim of
kernel checking, Comparator/NanoDa success, acceptance or external submission is
made. The recorded finite checks support the rational prototype, not an unbounded
empirical proof. The manuscript identifies all formalization and model boundaries.

A verification environment can run these commands from `lean/`:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge.py --check
```

Run the supplied Comparator configuration using the executable and ordinary
sandbox furnished by the Palomar verification environment. The archive does not
bundle or bypass that environment. Its `permitted_axioms` are only `propext`,
`Quot.sound` and `Classical.choice`. Successful future builds and comparator runs
must be recorded before representing the result as kernel verified.

## Reproducible complete archive

From the question directory:

```sh
python3 checks/verify.py
python3 checks/audit.py
python3 checks/package.py
python3 checks/package.py --check
sha256sum -c submission.sha256
```

The fixed-timestamp ZIP contains the paper, Lean project, independent submission
interfaces, prototype, tests, provenance/review notes, license and content manifest.
The manifest records SHA-256 and size for each content member. Build caches,
LaTeX intermediates, the ZIP itself and its checksum are excluded. The archive
preserves this question directory as its single top-level directory.
