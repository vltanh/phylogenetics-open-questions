# Palomar handoff: coalescent principal-line sampling laws

**Catalogue question:** `nye2011.4`

**Result status:** Partial

**Formal status:** source-reviewed, uncompiled draft; 66 independent targets

This package follows the requested `fischer2025-perfect.3-fixing-taxon-extremum` layout. It provides a paper, pinned Lean sources, independent Challenge/Solution environments, v0.4 metadata, executable checks, and a reproducible submission archive. It has not been externally registered with or accepted by Palomar.

## Deliverables

| Path | Purpose |
| --- | --- |
| `docs/paper.tex`, `docs/formal_correspondence.tex`, `docs/paper.pdf` | Complete manuscript and explicit paper-to-Lean correspondence |
| `docs/FORMAL_SCOPE.md` | All 66 targets and the precise mathematical/formal boundary |
| `docs/VERIFICATION.md` | Completed checks and pending proof-checker work |
| `docs/SOURCES.md`, `docs/SELECTION.md`, `docs/QUESTION.tsv` | Literature attribution, repository audit, and source question |
| `lean/CoalescentPCA/{Defs,Algebra,SamplingDefs,Sampling,Model}.lean` | Definitions and complete proof source |
| `lean/CoalescentPCA.lean` | Library entry point |
| `lean/lean-toolchain`, `lean/lakefile.toml`, `lean/lake-manifest.json` | Exact toolchain and dependency pins |
| `lean/palomar/CoalescentPCA/{Challenge,Solution}.lean` | Independent statement and proof-replay environments |
| `lean/palomar/CoalescentPCA/comparator.json` | 66 target comparisons and permitted standard axioms |
| `lean/palomar/CoalescentPCA/formalization.yaml` | Palomar v0.4 metadata |
| `lean/scripts/Audit.lean` | Future axiom-dependency report |
| `checks/model.py`, `checks/verify.py`, `checks/package.py` | Reference calculations, executable checks, and package generation |
| `submission.zip`, `SHA256SUMS`, `ARCHIVE_SHA256` | Submission artifact and integrity manifests |

The Challenge and Solution each import only Mathlib and receive literal copies of the definitions. The Challenge has deliberate statement placeholders. The standalone Solution replays the complete proof source without importing the Challenge or a solved project library. Of the 66 targets, 47 concern algebra, five instantiate the actual exponential model parameter, and 14 concern sampling and distributional transport.

## Scope for a submission description

The proposed contribution is the model-specific principal-line sampling analysis, including the native consensus-anchor discontinuity, its two-atom critical law, the resolved and star cases, and symmetry-preserving/recentred inference. The known MSC density, known majority threshold, deterministic principal-line reduction, and general probability principles are credited in the paper and source audit.

The formal development proves the literal finite-sample identities, parameter and covariance calculations, an iid vector CLT derived from Mathlib's scalar theorem and Cramér–Wold, folded/three-way continuous mappings, actual binary weak-limit and remainder transport, and the stated bootstrap-CDF implications. Its model-specific density, geometry, strong-law/remainder, conditional-bootstrap, count-limit, recurrence, and adaptive-selector bridges are explicit. Do not describe the package as a fully mechanized MSC model, a verified conditional bootstrap implementation, or a complete general-taxon solution.

## Reproduce the non-Lean checks and archive

Run from the question directory:

```sh
python3 checks/verify.py
python3 checks/package.py --bundle
```

`verify.py` uses Python's standard library. The package script additionally needs PyYAML and jsonschema. It generates the independent Palomar files and axiom-report script, verifies source synchronization and metadata, then writes the archive and manifests. To check existing generated files without rewriting them, run:

```sh
python3 checks/package.py --check
```

The archive contains this question's deliverables, excluding the archive itself, checksum self-references, Python caches, and TeX auxiliary files. It uses fixed archive timestamps. `SHA256SUMS` records the included source files; `ARCHIVE_SHA256` records the final archive digest. Regenerate the bundle after any source, metadata, or PDF change. These commands do not upload or register anything. Final execution and PDF review status are recorded in [docs/VERIFICATION.md](docs/VERIFICATION.md).

Build the manuscript from `docs/` so that `formal_correspondence.tex` resolves correctly. Review the rendered PDF after both TeX passes and before generating the final archive.

## Pending Lean and Comparator validation

The toolchain is `leanprover/lean4:v4.37.0-rc1`; Mathlib is pinned to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

From the question directory, future validation is:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

Inspect the printed axiom dependencies. Run the separately installed [Lean Comparator](https://github.com/leanprover/comparator) with `palomar/CoalescentPCA/comparator.json` using that tool's documented interface. The configuration requests NanoDa and permits only `propext`, `Quot.sound`, and `Classical.choice`. Expected comparison coverage is all 66 public targets, with matching definitions and no proof holes in Solution.

These are pending steps. Any elaboration, dependency, or comparison failure must be resolved before describing the result as kernel verified. Source review and numerical checks do not substitute for these runs; external Palomar submission remains a separate action.
