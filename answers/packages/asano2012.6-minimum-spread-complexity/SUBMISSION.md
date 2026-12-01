# Palomar submission handoff

Prepared for submission; not externally submitted or accepted.

## Project coordinates

- Question directory: `asano2012.6-minimum-spread-complexity`
- Project path within the repository: `drafts/asano2012.6-minimum-spread-complexity/lean`
- Project path after unpacking `submission.zip`: `lean`
- Challenge module: `MinimumSpread.Challenge`
- Solution module: `MinimumSpread.Solution`
- Comparator config: `palomar/MinimumSpread/comparator.json`
- Metadata: `palomar/MinimumSpread/formalization.yaml`
- Lean and Mathlib: `v4.37.0-rc1`
- Exact Mathlib revision: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`

The manifest and transitive Lake dependency file are included. The metadata is
validated against the supplied official v0.4 schema (schema Git blob
`19f4a46a1bc0e4798dca7bcb7ed57281b1c8c996`).

## Checks already performed

```sh
python checks/verify.py
python checks/static_review.py
python checks/package.py --check
```

The optional MILP checks require SciPy; static metadata validation requires
PyYAML and jsonschema. The default exact solver is standard-library only.

## Lean build and audit

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The build and audit passed. The independent Challenge has 38 intentional
target holes. The axiom audit imports the library and Solution and permits
only `propext`, `Quot.sound` and `Classical.choice`.

The fixed-threshold complexity conclusion uses the cited classical
consecutive-ones theorem. Comparator, NanoDa and external submission remain
pending.

## Rebuild the paper and archive

With a normal TeX installation:

```sh
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
cd ..
python checks/package.py
python checks/package.py --check
```

The ZIP has fixed member timestamps and excludes caches, build logs and itself.
`MANIFEST.sha256` records every included source/document hash; `submission.sha256`
records the archive hash. The archive contains the complete standalone package,
including the paper and all Lean source.
