# Radial distribution package

The project directory is `answers/packages/monod2026.4-radial-distributions/lean`.

| Field | Value |
| --- | --- |
| Challenge module | `RadialDistributions.Challenge` |
| Solution module | `RadialDistributions.Solution` |
| Comparator config, relative to project | `palomar/RadialDistributions/comparator.json` |
| Registry metadata, relative to project | `palomar/RadialDistributions/formalization.yaml` |
| Lean / Mathlib release | `v4.37.0-rc1` |
| Paper | `docs/paper.pdf`, `docs/paper.tex` |
| Source question | `source-question.json` |

## Formal scope

The library proves the volume formulas for a finite family of rank maps
and derives the center limit from a shell integral. The [manuscript](docs/paper.pdf)
gives the ultrametric atlas interpretation, Tonelli conversion and full
Gamma–Dirichlet sampler argument. The Lean kernel and axiom audit cover
the library and Solution.

## Reproduction

```sh
python3 checks/source_audit.py
python3 checks/package_submission.py --check
sha256sum -c MANIFEST.sha256
sha256sum -c palomar-submission.zip.sha256
cd lean
lake build
lake env lean scripts/Audit.lean
```
