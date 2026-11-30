# Palomar source package

**Prepared for review; not externally submitted. Lean remains uncompiled.**

- Repository: `vltanh/phylogenetics-open-questions`
- Question directory: `neighbor-net.1-exact-conditioning`
- Project path after extraction: `neighbor-net.1-exact-conditioning/lean`
- Metadata: `palomar/NeighborConditioning/formalization.yaml`
- Comparator configuration: `palomar/NeighborConditioning/comparator.json`
- Challenge: `NeighborConditioning.Challenge`
- Solution: `NeighborConditioning.Solution`
- Lean/Mathlib: `v4.37.0-rc1`, with exact dependency revisions in `lake-manifest.json`

The Challenge imports only Mathlib and copies the canonical definitions independently. It does
not import the solution library. The Solution repeats the same definitions and theorem types,
then proves the targets from the library. Static comparison enforces definition/type identity.
Only the Challenge has intentional holes. An independent replay is still required before any
kernel-verification claim.

## Reproduce the completed non-kernel checks

```sh
python checks/verify.py
python lean/scripts/sync_palomar.py --check
python checks/validate_package.py
python checks/package.py
sha256sum -c palomar-submission.sha256
```

The numerical spectrum checks require NumPy; the rational certificate implementation uses only
the Python standard library. PDF source can be rebuilt with `latexmk -pdf paper.tex` from `docs/`
on a configured TeX installation.

## Pending formal replay

From `lean/` in an environment with the pinned toolchain and dependencies:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/NeighborConditioning/comparator.json
```

The audit prints each target's axioms; permitted standard axioms are `propext`, `Classical.choice`
and `Quot.sound`. The Comparator config requests NanoDa as well. These commands are instructions,
not a report of successful execution. Neither Comparator nor NanoDa was run in this session.

## Archive integrity

`SOURCE_MANIFEST.json` lists the exact path, byte length and SHA-256 of every packaged source
and manuscript file, excluding the manifest itself and the ZIP/checksum. The ZIP contains those
files and the manifest under the single question directory. Timestamps and ordering are fixed
for deterministic regeneration. `palomar-submission.sha256` hashes the final archive.

The user has authorized repository publication and package preparation. No journal, registry or
Palomar service submission has been made on the user's behalf.
