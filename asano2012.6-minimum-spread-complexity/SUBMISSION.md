# Palomar submission handoff

Prepared for submission; not externally submitted or accepted.

## Project coordinates

- Question directory: `asano2012.6-minimum-spread-complexity`
- Project path within the repository: `asano2012.6-minimum-spread-complexity/lean`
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

## Kernel/comparator steps still required

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/MinimumSpread/comparator.json
```

These commands were prepared but **not executed**. They may expose elaboration
or API issues that source review cannot detect. The Challenge intentionally
has 38 target holes; no Solution or canonical proof-library holes are present.
The enforcing audit imports every library module and Solution with proof bodies
visible, scans their declaration dependencies, and rejects any axiom outside
`propext`, `Quot.sound` and `Classical.choice`.

The submission must describe the result as a source-reviewed uncompiled draft.
The fixed-threshold complexity conclusion uses the cited classical
consecutive-ones theorem; it is not represented as a new kernel-verified
NP-completeness proof. No external submission or acceptance is authorized by
this file alone.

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
