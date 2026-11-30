# Palomar submission package

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`. The package is prepared for submission and source review; it has not been submitted or compiled.

## Entry points

| Item | Path or value |
|---|---|
| Repository project path | `qr-star.5-stride-consistency/lean` |
| Extracted archive project path | `qr-star.5-stride-consistency/lean` |
| Toolchain | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib | `v4.37.0-rc1`, locked revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| Challenge | `StrideConsistency.Challenge` |
| Solution | `StrideConsistency.Solution` |
| Comparator | `palomar/StrideConsistency/comparator.json` |
| Official v0.4 metadata | `palomar/StrideConsistency/formalization.yaml` |
| Target registry | `scripts/targets.json` |
| Axiom audit | `scripts/Audit.lean` |
| Paper | `../docs/paper.pdf` and `../docs/paper.tex` |

The Challenge independently imports Mathlib, repeats only the canonical definitions, and exposes sixteen theorem statements. Its sixteen `sorry` placeholders are deliberate. The Solution imports the proof library and proves each identical statement by the corresponding library theorem. Comparator permits only the usual `propext`, `Quot.sound`, and `Classical.choice` axioms and requests NanoDa; these are allowed settings, not a claim that a kernel audit has been run.

## Reproduce the source package

From this question directory:

```sh
python checks/verify.py
python lean/scripts/sync_interfaces.py --check
python checks/package.py --check
```

The independent checker needs only Python's standard library. Package validation additionally uses PyYAML and `jsonschema`. The unchanged official schema is included with its provenance in `checks/SCHEMA_SOURCE.md`.

To rebuild after a source change:

```sh
python lean/scripts/sync_interfaces.py
latexmk -pdf -interaction=nonstopmode -halt-on-error -cd docs/paper.tex
python checks/package.py --build
python checks/package.py --check
```

`submission.zip` has a single top-level `qr-star.5-stride-consistency/` directory containing the complete deliverable. It excludes generated TeX intermediates, caches, and the archive/checksum files themselves. `source_manifest.json` records SHA-256 hashes of included source files. `submission.zip.sha256` records the final archive checksum.

## Future kernel and Comparator checks

Not executed for this draft, as requested:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/StrideConsistency/comparator.json
```

The final command follows the Fischer reference and requires an installed Comparator environment and bubblewrap. The package does not silently install or execute an external submission tool.

## Claim boundary

The numbered paper statements match the formal targets. The unnumbered model specialization supplies standard continuous-time Poisson/Yule identities and the source-to-detector interpretation, as documented in `PROOF_MAP.md`. Neither code execution nor an imported perfect-detector assumption is presented as a formal proof of the GDL process. Report the result as **partial resolution with source-reviewed, uncompiled Lean drafts** until formal checking and specialist review are complete.
